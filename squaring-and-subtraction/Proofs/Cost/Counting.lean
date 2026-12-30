module

public import Proofs.Cost.Coupled
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-! The number of tests needed to force an exact integer shadow is
bounded by a polynomial in the overhead raised to a linear power. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset Polynomial

def stride (C : ℕ) := 2*(budget C*3+1)
def samples (C d : ℕ) :=
  Fintype.card (Shape (budget C)) * costBound (budget C*3) (stride C+(C+1)) d

variable {p : ℤ[X]} {a C t d : ℕ} {S : Finset ℕ}
    {V : ℕ → ℕ → ℕ} {W : ℕ → Word}

lemma shape_card (M : ℕ) :
    Fintype.card (Shape M) = (M+1)*(2*((M+1)*(M+1)))^M := by
  simp [Shape]

lemma labels_card (M : ℕ) : (labels M).card = M*3 := by simp [labels]

lemma obtain_shadow (hp : p.Monic) (hd : 0 < p.natDegree)
    (tr : ∀ i ∈ S, Trial p C i (V i) (W i))
    (eq : ∀ i ∈ S, ∀ j ∈ S,
      shape (budget C) (V i) (i+C) (W i) = shape (budget C) (V j) (j+C) (W j))
    (gap : C+2 ≤ d) (size : costBound (budget C*3) (stride C+(C+1)) d < S.card) :
    ∃ a ∈ S, ∃ t ∈ S, a+d ≤ t ∧ ∃ b, Shadow (V t) b (t+C) (a+C) ∧
      b (t+C) = tower t^p.natDegree := by
  classical
  let f := fun j i => param (V i) (W i) j
  obtain ⟨a,ha,t,ht,T,sub,nt,ct,le,late,tag⟩ :=
    extract (labels (budget C)) f (stride C+(C+1)) d S (by rw [labels_card];exact size)
  let K : Mask := fun j => decide (f j t = f j a ∧ ∀ i ∈ T, f j i = f j a)
  have h := tr t ht
  have g := tr a ha
  have mono : labels (rank (V t) (t+C)) ⊆ labels (budget C) :=
    product_subset_product (range_mono h.few) (Subset.rfl)
  have fixed (j : Label) (_ : j ∈ labels (rank (V t) (t+C))) (e : K j = true) :
      param (V t) (W t) j = param (V a) (W a) j := (of_decide_eq_true e).1
  obtain ⟨b,hb⟩ := mask_exists h.plays K
  obtain ⟨c,hc⟩ := mask_exists g.plays K
  have same := same_scale h g (eq t ht a ha) fixed hb hc
  have small : 2*T.card ≤ 2^stride C := by
    rw [labels_card] at ct
    exact (Nat.mul_le_mul_left 2 ct).trans (Nat.lt_two_pow_self (n:=stride C)).le
  have mix := compare_trials h hb (V:=V) (W:=W)
    (fun i hi => tr i (sub hi)) (fun i hi => eq t ht i (sub hi)) (by
      intro j hj
      unfold Split
      split
      · rename_i e
        have l : f j t = f j a ∧ ∀ i ∈ T, f j i = f j a := of_decide_eq_true e
        exact ⟨rfl,fun i hi => (l.2 i hi).trans l.1.symm⟩
      rename_i e
      exact (tag j (mono hj)).resolve_left (fun q => e (decide_eq_true q))) small
  refine ⟨a,ha,t,ht,le,b,late_mask h g (eq t ht a ha) fixed hb,?_⟩
  exact exact_projection h g hp hd (by omega) hb hc same mix nt (W:=W)
    (fun i hi => tr i (sub hi)) (fun i hi => by have := late i hi;omega)

lemma count_trials (hp : p.Monic) (hd : 0 < p.natDegree)
    (cost : ∀ i ∈ S, weight p+3 ≤ i ∧ length (input p i) ≤ i+C)
    (gap : C+2 ≤ d) (size : samples C d < S.card) :
    ∃ a ∈ S, ∃ t ∈ S, a+d ≤ t ∧ ∃ u w b, Trial p C t u w ∧
      Shadow u b (t+C) (a+C) ∧ b (t+C) = tower t^p.natDegree := by
  classical
  have all (i : ℕ) : ∃ u w, i ∈ S → Trial p C i u w := by
    by_cases h : i ∈ S
    · obtain ⟨u,w,z⟩ := trial_exists hp hd (cost i h).1 (cost i h).2
      exact ⟨u,w,fun _ => z⟩
    exact ⟨id,⟨id,id,fun _ => false⟩,fun e => (h e).elim⟩
  choose v w h using all
  let f (i : ℕ) := shape (budget C) (v i) (i+C) (w i)
  obtain ⟨y,_,big⟩ := many_fiber S univ f (fun _ _ => mem_univ _)
    (n:=costBound (budget C*3) (stride C+(C+1)) d) (by rw [card_univ];exact size)
  obtain ⟨a,ha,t,ht,le,b,sh,e⟩ := obtain_shadow hp hd (V:=v) (W:=w)
    (fun i hi => h i (mem_filter.mp hi).1)
    (fun i hi j hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) gap big
  exact ⟨a,(mem_filter.mp ha).1,t,(mem_filter.mp ht).1,le,_,_,b,h t (mem_filter.mp ht).1,sh,e⟩

end AMC.Cost
