module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
noncomputable section

/-- Coherent positive transition amplitudes accumulate a linear deficit. -/
theorem prefix_product_deficit (a : ℕ → ℝ) (δ : ℝ) (m : ℕ)
    (ha : ∀ i<m, 0≤a i ∧ a i≤1) (hdef : ∀ i<m, 1-a i≤δ) :
    let P := ∏ i∈Finset.range m, a i
    0≤P ∧ P≤1 ∧ 1-P≤(m:ℝ)*δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hP0,hP1,hPd⟩ := ih (fun i hi => ha i (by omega)) (fun i hi => hdef i (by omega))
    have hlast := ha m (by omega)
    have hlastD := hdef m (by omega)
    dsimp only
    rw [Finset.prod_range_succ]
    refine ⟨mul_nonneg hP0 hlast.1,?_,?_⟩
    · calc
        _ ≤ 1*1 := mul_le_mul hP1 hlast.2 hlast.1 (by norm_num)
        _ = 1 := by norm_num
    · have hsmall := mul_le_mul_of_nonneg_right hP1 (sub_nonneg.mpr hlast.2)
      push_cast
      nlinarith

theorem prefix_product_absolute_deficit (a : ℕ → ℝ) (δ : ℝ) (m : ℕ)
    (ha : ∀ i<m, 0≤a i ∧ a i≤1) (hdef : ∀ i<m, 1-a i≤δ) :
    |(∏ i∈Finset.range m, a i)-1|≤(m:ℝ)*δ := by
  have h := prefix_product_deficit a δ m ha hdef
  dsimp only at h
  rw [abs_of_nonpos (sub_nonpos.mpr h.2.1)]
  linarith [h.2.2]

theorem prefix_product_failure_deficit (a : ℕ → ℝ) (δ : ℝ) (m : ℕ)
    (ha : ∀ i<m, 0≤a i ∧ a i≤1) (hdef : ∀ i<m, 1-a i≤δ) :
    1-(∏ i∈Finset.range m, a i)^2≤2*(m:ℝ)*δ := by
  have h := prefix_product_deficit a δ m ha hdef
  dsimp only at h
  nlinarith [sq_nonneg (1-(∏ i∈Finset.range m, a i))]

#print axioms prefix_product_deficit
#print axioms prefix_product_absolute_deficit
#print axioms prefix_product_failure_deficit
end
end AiMath.Quantum.Hamming
