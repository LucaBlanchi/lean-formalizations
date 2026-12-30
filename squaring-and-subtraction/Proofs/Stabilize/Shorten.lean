module

public import Proofs.Stabilize.Known

/-! Drop the square immediately after a cut and replay all later gates
using only multiplication. The shortened chain returns a square root at
each register where the leading monomial is exact. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Cost

structure Skips (a b : Seq) (w : Word) (d r : ℕ) : Prop where
  chain : Chain b (r-1)
  same : ∀ i ≤ d, b i = a i
  step : ∀ i, d < i → i < r →
    b i = if a (i+1) = a i^2 then b (i-1)^2 else b (w.left i-1) * b (w.right i-1)

variable {a b : Seq} {w : Word} {d r i j : ℕ}

lemma shorten (ha : Chain a r) (hw : Plays a r w) (h : d < r) :
    ∃ b, Skips a b w d r := by
  induction r,h using Nat.le_induction with
  | base => exact ⟨a,ha.take (by omega),fun _ _ => rfl,fun _ l u => by omega⟩
  | succ r h ih =>
    obtain ⟨b,hb⟩ := ih (ha.take (by omega)) (fun k hk => hw k (by omega))
    have step := hw r (by omega)
    let z := if a (r+1) = a r^2 then b (r-1)^2 else b (w.left r-1) * b (w.right r-1)
    have more : ∃ c, Chain c r ∧ (∀ i ≤ r-1, c i = b i) ∧ c r = z := by
      have ex : ∃ p ≤ r-1, ∃ q ≤ r-1, z = b p * b q := by
        unfold z
        split
        · exact ⟨_,le_rfl,_,le_rfl,sq _⟩
        exact ⟨_,Nat.sub_le_sub_right step.1 1,_,Nat.sub_le_sub_right step.2.1 1,rfl⟩
      obtain ⟨p,hp,q,hq,e⟩ := ex
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
        hb.chain.append hp hq (.inr e)
    obtain ⟨c,hc,old,new⟩ := more
    refine ⟨c,hc,fun i hi => (old i (by omega)).trans (hb.same i hi),?_⟩
    intro i l u
    have e := hw i (by omega)
    have le : i ≤ r := by omega
    rw [old (i-1) (by omega),old _ (Nat.sub_le_sub_right (e.1.trans le) 1),
      old _ (Nat.sub_le_sub_right (e.2.1.trans le) 1)]
    rcases le.eq_or_lt with rfl|lt
    · exact new
    exact (old i (by omega)).trans (hb.step i l lt)

def RootAt (a b : Seq) (i : ℕ) := b (i-1)^2 = a i

lemma Skips.run (h : Skips a b w d r) (l : d ≤ j) (u : j ≤ i) (hi : i ≤ r)
    (e : rank a j = rank a i) (start : d < j → RootAt a b j) :
    d < i → RootAt a b i := by
  induction i,u using Nat.le_induction with
  | base => exact start
  | succ i u ih =>
    intro _
    have bound := rank_mono a u
    rw [rank_step] at e
    split at e
    case isFalse => omega
    rename_i sqr
    unfold RootAt
    rw [Nat.add_sub_cancel,sqr]
    rcases (l.trans u).eq_or_lt with eq|lt
    · rw [h.same i eq.ge]
    rw [h.step i lt hi,ite_eq_left sqr,show b (i-1)^2 = a i from ih (by omega) e lt]

lemma choose_eventual {α : Type} [Inhabited α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in F, ∃ b, P n b) : ∃ B : ℕ → α, ∀ᶠ n in F, P n (B n) := by
  classical
  refine ⟨fun n => if e : ∃ b, P n b then e.choose else default,?_⟩
  filter_upwards [h] with n hn
  rw [dite_eq_left hn]
  exact hn.choose_spec

lemma Series.shorten {A : Chains} {W : Words} {r d : Seq}
    (H : Series A W r) (h : ∀ᶠ n in F, d n < r n) :
    ∃ B : Chains, ∀ᶠ n in F, Skips (A n) (B n) (W n) (d n) (r n) := by
  refine choose_eventual (P:=fun n b => Skips (A n) b (W n) (d n) (r n)) ?_
  filter_upwards [H.chain,H.word,h] with n a w e
  exact Stabilize.shorten a w e


def cut (t : Seq) (L : ℕ) : Seq := fun n => t n + L

def Separated (A : Chains) (d : Seq) (M : ℕ) :=
  ∀ k < M, (∀ᶠ n in F, pos (A n) k < d n) ∨ Large (fun n => pos (A n) k - d n)

lemma subtract_const {s t : Seq} (h : Large (fun n => s n-t n)) (L : ℕ) :
    Large (fun n => s n - cut t L n) := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (k+L))] with n hn
  unfold cut
  omega

lemma separate (A : Chains) (t : Seq) (M : ℕ) :
    ∃ L, ∀ l ≥ L, Separated A (cut t l) M := by
  induction M with
  | zero => exact ⟨0,fun _ _ _ h => by omega⟩
  | succ M ih =>
    obtain ⟨L,hL⟩ := ih
    rcases dichotomy (fun n => pos (A n) M - t n) with ⟨k,e⟩|g
    · refine ⟨L+k+1,fun l hl j hj => ?_⟩
      rcases (show j ≤ M by omega).eq_or_lt with rfl|u
      · left
        filter_upwards [e] with n hn
        unfold cut;omega
      exact hL l (by omega) j u
    refine ⟨L,fun l hl j hj => ?_⟩
    rcases (show j ≤ M by omega).eq_or_lt with rfl|u
    · exact .inr (subtract_const g l)
    exact hL l hl j u

end AMC.Stabilize
