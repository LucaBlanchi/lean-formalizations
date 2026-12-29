module

public import Proofs.Bands

/-! A frontier of states indexed by the number of retained query layers.
Appending a query updates every layer at once. The new band is orthogonal
to the existing sector of the same layer, so merging them costs one query.
This avoids sorting a list of projections. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A Z : Type} [Fintype W] [Fintype A]

structure Flag (W : Type) where
  level : ℕ → Submodule ℝ (Vec W)
  mono : Monotone level
  zero : level 0 = ⊥

abbrev Lives (S : Submodule ℝ (Vec W)) (P : Oracle A W) := ∀ i v, P.part i v ∈ S

structure Frontier (S : Flag W) (J : Z → Vec W) (t : ℕ)
    (u : Cube A → Z → Vec W) where
  f : ℕ → Cube A → Z → Vec W
  small : ∀ k x z, f k x z ∈ S.level (t+1)
  base : ∃ U, Circuit A W 0 U ∧ ∀ x z, U x (J z) = f 0 x z
  full : ∀ k, t ≤ k → ∀ x z, f k x z = u x z
  next : ∀ k, ∃ P : Oracle A W, Lives (S.level (t-k)) P ∧
    ∀ x z, f (k+1) x z = P.step x (f k x z)

namespace Frontier

variable {S : Flag W} {J : Z → Vec W} {t : ℕ} {u : Cube A → Z → Vec W}

def init (S : Flag W) (J : Z → Vec W) (h : ∀ z, J z ∈ S.level 1) :
    Frontier S J 0 (fun _ : Cube A => J) where
  f _ _ := J
  small _ _ := h
  base := ⟨_,.start,fun _ _ => rfl⟩
  full _ _ _ _ := rfl
  next k := ⟨Oracle.idle _ _,by simp [Lives,Oracle.idle],by simp⟩

def free (F : Frontier S J t u) (G : Gate W) (h : ∀ n v, v ∈ S.level n → G.act v ∈ S.level n) :
    Frontier S J t (fun x z => G.act (u x z)) where
  f k x z := G.act (F.f k x z)
  small k x z := h _ _ (F.small k x z)
  base := by
    obtain ⟨U,hU,he⟩ := F.base
    exact ⟨_,hU.free G,fun x z => congrArg G.act (he x z)⟩
  full k hk x z := congrArg G.act (F.full k hk x z)
  next k := by
    obtain ⟨P,hP,hf⟩ := F.next k
    exact ⟨P.rotate G,fun i v => h _ _ (hP i (G.reverse.act v)),
      fun x z => by rw [hf,P.rotate_step]⟩

theorem update (F : Frontier S J t u) (P : Oracle A W) (G : Gate W)
    (hp : ∀ n, P.stable (S.level n))
    (hg : ∀ n v, v ∈ S.level n → G.act v ∈ S.level (n+1))
    (hg0 : G.act 0 = 0)
    (hs : ∀ n i v, v ∈ S.level n → G.act (P.part i v) ∈ S.level n) :
    Nonempty (Frontier S J (t+1) (fun x z => G.act (P.step x (u x z)))) := by
  let R (k : ℕ) := P.band (hp (t+1-k)) (hp (t+1)) (S.mono (Nat.sub_le _ _))
  refine ⟨⟨fun k x z => G.act ((R k).step x (F.f k x z)),?_,?_,?_,?_⟩⟩
  · intro k x z
    exact hg _ _ (P.band_step _ _ _ _ (F.small k x z))
  · obtain ⟨U,hU,he⟩ := F.base
    refine ⟨_,hU.free G,fun x z => ?_⟩
    simp only [he]
    rw [show R 0 = P.band (hp (t+1)) (hp (t+1)) le_rfl from rfl,Oracle.band_idle]
  · intro k hk x z
    have hu := F.small k x z
    rw [F.full k (by omega)] at hu ⊢
    refine congrArg G.act (P.band_full _ _ _ _ hu ?_)
    rw [Nat.sub_eq_zero_of_le hk,S.zero]
  intro k
  obtain ⟨Q,hQ,hf⟩ := F.next k
  have le : S.level (t-k) ≤ S.level (t+1-k) := S.mono (by omega)
  let B := P.band (hp (t-k)) (hp (t+1-k)) le
  have e : Oracle.apart B Q := fun i j v => P.band_zero _ _ _ i (hQ j v)
  have f : Oracle.apart (R k) Q := fun i j v => P.band_zero _ _ _ i (le (hQ j v))
  have g : Oracle.apart (R k) B := fun i j v => P.band_zero _ _ _ i (P.band_mem _ _ _ j v)
  have he : ∀ i, (R (k+1)).part i = B.part i + (R k).part i := by
    intro i
    unfold R B
    simp only [Nat.succ_sub_succ_eq_sub]
    exact P.band_add _ _ _ _ _ _
  refine ⟨(B.join Q e).rotate G,?_,?_⟩
  · intro i v
    change G.act (B.part i (G.reverse.act v) + Q.part i (G.reverse.act v)) ∈ _
    rw [map_add]
    refine (S.level _).add_mem ?_ ?_
    · rw [show B.part i (G.reverse.act v) = _ from P.band_apply _ _ _ _ _,map_sub]
      exact (S.level _).sub_mem (hs _ _ _ (proj_mem _ _)) (le (hs _ _ _ (proj_mem _ _)))
    by_cases h : k ≤ t
    · have eq : t+1-k=t-k+1 := by omega
      rw [eq]
      exact hg _ _ (hQ i _)
    have hz := hQ i (G.reverse.act v)
    rw [Nat.sub_eq_zero_of_le (by omega : t ≤ k),S.zero,Submodule.mem_bot] at hz
    rw [hz,hg0]
    exact (S.level _).zero_mem
  intro x z
  rw [hf,Oracle.rotate_step,Oracle.join_step,Oracle.merge B (R k) (R (k+1)) he g.flip]
  have comm (v : Vec W) : (R k).step x (Q.step x v) = Q.step x ((R k).step x v) := by
    rw [← Oracle.join_step _ _ f,Oracle.merge Q (R k) ((R k).join Q f) _ f.flip]
    intro i
    exact add_comm _ _
  rw [comm]

theorem run (F : Frontier S J t u) (k : ℕ) :
    ∃ U, Circuit A W k U ∧ ∀ x z, U x (J z) = F.f k x z := by
  induction k with
  | zero => exact F.base
  | succ k ih =>
    obtain ⟨U,hU,he⟩ := ih
    obtain ⟨P,_,hp⟩ := F.next k
    exact ⟨_,hU.query P,fun x z => by rw [hp,he]⟩

theorem irrelevant (F : Frontier S J t u) {d : ℕ} (b : Vec W)
    (hb : ∀ v ∈ S.level d, inner b v = 0) (x : Cube A) (z : Z)
    {k r : ℕ} (hk : t-d ≤ k) (hr : k ≤ r) :
    inner b (F.f r x z) = inner b (F.f k x z) := by
  induction r,hr using Nat.le_induction with
  | base => rfl
  | succ r h ih =>
    obtain ⟨P,hP,hf⟩ := F.next r
    rw [hf,Oracle.step,add_right,hb _ ((S.level d).sum_mem fun i _ =>
      (S.level d).smul_mem _ (S.mono (by omega : t-r ≤ d) (hP i _))),add_zero,ih]

theorem extract (F : Frontier S J t u) {d : ℕ} :
    ∃ U, Circuit A W (t-d) U ∧ ∀ b : Vec W, (∀ v ∈ S.level d, inner b v = 0) →
      ∀ x z, inner b (U x (J z)) = inner b (u x z) := by
  obtain ⟨U,hU,he⟩ := F.run (t-d)
  refine ⟨U,hU,fun b hb x z => ?_⟩
  rw [he,← F.irrelevant b hb x z le_rfl (Nat.sub_le t d),F.full t le_rfl]

end Frontier
end ParityComposition
