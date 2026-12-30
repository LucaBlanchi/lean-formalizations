module
public import Proofs.Permutations.Random

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}
open Equiv
variable {a b : Perm V}

def posSet (u : V → ℝ) := univ.filter (fun v => 0 < u v)

theorem pos_iff {u : V → ℝ} {v : V} : v ∈ posSet u ↔ 0 < u v := by
  simp [posSet]

def cut (u : V → ℝ) (r : ℝ) := fun v => max (u v - r) 0

def variation (a b : Perm V) (u : V → ℝ) :=
  ∑ v, (|u v - u (a v)| + |u v - u (b v)|)

theorem shrink {x y r : ℝ} :
    |max (x-r) 0 - max (y-r) 0| ≤ |x-y| := by
  rw [abs_le]
  have h := le_abs_self (x - y)
  have k := neg_le_abs (x - y)
  rcases le_total (x-r) 0 with hx|hx <;> rcases le_total (y-r) 0 with hy|hy <;>
    simp only [max_eq_left, max_eq_right, hx,hy] <;> constructor <;> linarith

theorem drop_edge {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) (r : ℝ) (hr₀ : 0 ≤ r)
    (hr : ∀ i ∈ posSet u, r ≤ u i) (v : V) :
    (if v ∈ exits a b (posSet u) then r else 0) +
      (|cut u r v - cut u r (a v)| + |cut u r v - cut u r (b v)|) ≤
      |u v - u (a v)| + |u v - u (b v)| := by
  by_cases hv : v ∈ exits a b (posSet u)
  · rw [ite_eq_left hv]
    obtain ⟨hp,he⟩ := mem_filter.mp hv
    have e (w : V) (hw : w ∉ posSet u) :
        r + |cut u r v - cut u r w| ≤ |u v - u w| := by
      have hw0 : u w = 0 := le_antisymm (not_lt.mp (mt pos_iff.mpr hw)) (hu w)
      have := hr v hp
      simp only [cut,hw0,sub_zero,max_eq_left (sub_nonneg.mpr this)]
      rw [max_eq_right (sub_nonpos.mpr hr₀),sub_zero, abs_of_nonneg (sub_nonneg.mpr this),
        abs_of_nonneg (hu v)]
      linarith
    rcases he with h|h
    · linarith [e _ h,show |cut u r v - cut u r (b v)| ≤ |u v - u (b v)| from shrink]
    · linarith [e _ h,show |cut u r v - cut u r (a v)| ≤ |u v - u (a v)| from shrink]
  · rw [ite_eq_right hv,zero_add]
    exact add_le_add shrink shrink

end SoficEntropy.Permutations
