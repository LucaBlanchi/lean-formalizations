module

public import Proofs.TwistRung
public import Proofs.LevelLadder
public import Proofs.TwistCode

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B D E G M : Type} [CommGroup A] [Group B] [Group D] [Group E] [Group G]
  [AddCommGroup M] {α : B →* MulAut A} {j : RankFour →* A} {m n N k : ℕ}
  {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}
  {ρ : Act U M} {w : B} {hU : Wide U N}

def Kills (ρ : Act U M) (N : ℕ) := ∀ a : U, a.val ∈ fibreMod α N → ρ a = 1

lemma Kills.triv (ht : Kills ρ N) (hp : Level U p m) (hm : N ∣ m) : Triv p ρ :=
  fun a => ht _ (fibreMod_le hm ((hp.2 _).mp a.property))

def pulse (hU : Wide U N) (w : B) : U := ⟨inr w ^ N,hU.2 _⟩

lemma scalar_at (hU : Wide U N) (hp : Level U p m) (hw : ∀ b, Commute w b)
    (ha : ∀ a, α w a = a^2) (hk : ∀ a : A, a^(2^(N*k)) * a⁻¹ ∈ powers A m) :
    (∀ a, Commute (p (pulse hU w ^ k)) a) ∧
    ∀ x : p.ker, pulse hU w ^ k * x.val = (x^(2^(N*k))).val * pulse hU w ^ k := by
  have he : (inr w : Ext α)^(N*k) ∈ U := by rw [pow_mul]; exact U.pow_mem (hU.2 _) _
  rw [show pulse hU w ^ k = ⟨inr w ^ (N*k),he⟩ from Subtype.ext (pow_mul _ _ _).symm]
  exact hp.scalar_at hw ha he hk

def Batch (ρ : Act U M) (hU : Wide U N) (w : B) (m n : ℕ) :=
  m ∣ n ∧ ∃ k : ℕ, (∀ a : A, a^(2^(N*k))*a⁻¹ ∈ powers A m) ∧
    ∀ i : ℕ, i < 4 → ∃ r : Weight ρ (pulse hU w ^ k) ((2^(N*k))^(i+1)), m*r.m ∣ n

def Plan (ρ : Act U M) (hU : Wide U N) (w : B) : ℕ → ℕ → ℕ → Prop
  | 0,m,n => m ∣ n
  | k+1,m,n => ∃ a : ℕ, Batch ρ hU w m a ∧ Plan ρ hU w k a n

lemma Plan.dvd (h : Plan ρ hU w k m n) : m ∣ n := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih =>
    obtain ⟨_,hr,hs⟩ := h
    exact hr.1.trans (ih hs)

variable [IsMulTorsionFree A] (h : Localized j) (hw : ∀ b, Commute w b)
    (ha : ∀ a, α w a = a^2) (hU : Wide U N) (hN : N ≠ 0) (ht : Kills ρ N) (c : Code ρ)
include h hw ha hN ht c

lemma batch_exists (hm : m ≠ 0) (hd : N ∣ m) : ∃ n, n ≠ 0 ∧ Batch ρ hU w m n := by
  obtain ⟨_,_,_,_,hk,⟨k,rfl⟩,he,_⟩ := round_exists h hN hm
  let z := pulse hU w ^ k
  have hp := canonical U m
  have hc := (scalar_at hU hp hw ha he).1
  have hc' (x : U) : Commute (ρ z) (ρ x) := by
    change ρ z * ρ x = ρ x * ρ z
    rw [← map_mul,← map_mul]
    exact (ht.triv hp hd).same _ _ (by rw [map_mul,map_mul,(hc _).eq])
  let r (i : ℕ) := (c.weight z hc' ((2^(N*k))^(i+1))
    (one_lt_pow₀ (one_lt_pow₀ (by decide) hk) (Nat.succ_ne_zero i))).some
  let f (i : ℕ) := (r i).m
  exact ⟨m * ∏ i ∈ Finset.range 4, f i,
    mul_ne_zero hm (Finset.prod_ne_zero_iff.mpr fun i _ => (r i).nz),
    dvd_mul_right _ _,k,he,fun i hi => ⟨r i,
      Nat.mul_dvd_mul_left m (Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hi))⟩⟩

lemma plan_exists (k : ℕ) (hm : m ≠ 0) (hd : N ∣ m) : ∃ n, n ≠ 0 ∧ Plan ρ hU w k m n := by
  induction k generalizing m with
  | zero => exact ⟨m,hm,dvd_refl _⟩
  | succ k ih =>
    obtain ⟨_,ha,hr⟩ := batch_exists h hw ha hU hN ht c hm hd
    obtain ⟨_,hb,hs⟩ := ih ha (hd.trans hr.1)
    exact ⟨_,hb,_,hr,hs⟩

end ProfiniteFibres.Ordinary.Twisted
