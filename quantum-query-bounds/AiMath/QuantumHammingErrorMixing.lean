module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Error accounting after a classical readout. The event Good may depend
on the unknown input only in the analysis; it is not an implemented test. -/
theorem finite_error_mixture_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p e : ι → ℝ) (Good : ι → Prop) {ε₁ ε₂ : ℝ}
    (hp : ∀ i, 0≤p i) (hsum : (∑ i, p i) ≤ 1) (hε₂ : 0≤ε₂)
    (hbad : (∑ i ∈ Finset.univ.filter (fun i => ¬Good i), p i) ≤ ε₁)
    (hgood : ∀ i, Good i → e i ≤ ε₂) (hupper : ∀ i, ¬Good i → e i ≤ 1) :
    (∑ i, p i*e i) ≤ ε₁+ε₂ := by
  classical
  let G := Finset.univ.filter Good
  let B := Finset.univ.filter (fun i => ¬Good i)
  have hpart : (∑ i ∈ G, p i)+(∑ i ∈ B, p i) ≤ 1 := by
    have he := Finset.sum_filter_add_sum_filter_not Finset.univ Good p
    change (∑ i ∈ G, p i)+(∑ i ∈ B, p i) = ∑ i, p i at he
    rw [he]
    exact hsum
  have hBnon : 0 ≤ ∑ i ∈ B, p i := Finset.sum_nonneg (fun i _ => hp i)
  have hGle : (∑ i ∈ G, p i) ≤ 1 := by linarith
  have hGe : (∑ i ∈ G, p i*e i) ≤ (∑ i ∈ G, p i)*ε₂ := by
    calc
      _ ≤ ∑ i ∈ G, p i*ε₂ := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hgood i (Finset.mem_filter.mp hi).2) (hp i)
      _ = _ := by rw [Finset.sum_mul]
  have hBe : (∑ i ∈ B, p i*e i) ≤ ∑ i ∈ B, p i := by
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ p i*1 := mul_le_mul_of_nonneg_left
        (hupper i (Finset.mem_filter.mp hi).2) (hp i)
      _ = _ := mul_one _
  have hEpart := Finset.sum_filter_add_sum_filter_not Finset.univ Good (fun i => p i*e i)
  change (∑ i ∈ G, p i*e i)+(∑ i ∈ B, p i*e i)=∑ i, p i*e i at hEpart
  have hsmall := mul_le_mul_of_nonneg_right hGle hε₂
  dsimp [B] at hBe
  linarith

#print axioms finite_error_mixture_bound
end AiMath.Quantum.Hamming
