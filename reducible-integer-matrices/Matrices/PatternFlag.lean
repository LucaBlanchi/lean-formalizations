module

public import Matrices.FlagKernels
public import Matrices.KernelDim
public import Matrices.Patterns
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section


namespace Matrices
open Polynomial
variable {n r : ℕ} {k : Fin r → ℕ} {A : Mat n} {irr : Bool}

theorem HasPattern.flag (h : HasPattern k A.charpoly irr) :
    ∃ W : ℕ → Submodule ℚ (Fin n → ℚ), Monotone W ∧ W 0 = ⊥ ∧ W r = ⊤ ∧
      (∀ i, ∀ x ∈ W i, A.toLin' x ∈ W i) ∧
      (∀ i, Module.finrank ℚ (W i) = ∑ j : Fin r with j.val < i, k j) ∧
      (∀ i, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = ∑ j : Fin r with i ≤ j.val, k j ∧
        g ∣ A.charpoly ∧ W i = LinearMap.range (aeval A.toLin' g)) := by
  obtain ⟨f,hf,hc,e⟩ := h
  have hm : ∀ i, (f i).Monic := fun i => (hf i).1
  have hd : ∀ i, (f i).natDegree = k i := fun i => (hf i).2.1
  have hp : A.toLin'.charpoly = ∏ j, f j := by rw [Matrix.charpoly_toLin', e]
  have hz : aeval A.toLin' (∏ j, f j) = 0 := by
    rw [← hp, LinearMap.aeval_self_charpoly]
  refine ⟨flagKernel A.toLin' f, flagKernel_mono _ _, flagKernel_zero _ _,
    flagKernel_last hz, fun i _ hx => flagKernel_invariant _ _ i hx, ?_, ?_⟩
  · intro i
    unfold flagKernel
    rw [primary_kernel_finrank (prefix_coprime_suffix hc i)
      (hp.trans (prefix_mul_suffix f i).symm), prefixProduct_natDegree hm]
    simp only [hd]
  · intro i
    refine ⟨suffixProduct f i, suffixProduct_monic hm i, ?_, ?_, (flagKernel_split hc hz i).2.1⟩
    · simp only [suffixProduct_natDegree hm, hd]
    · rw [e, ← prefix_mul_suffix f i]
      exact dvd_mul_left _ _
end Matrices
