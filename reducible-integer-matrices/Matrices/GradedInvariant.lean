module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section


namespace Matrices
open Module Submodule
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R M) (level : ι → ℕ)

def gradedFlag (k : ℕ) : Submodule R M := span R (b '' {i | level i < k})

omit [Fintype ι] [DecidableEq ι] in
theorem mem_gradedFlag (k : ℕ) (x : M) :
    x ∈ gradedFlag b level k ↔ ∀ i, k ≤ level i → b.repr x i = 0 := by
  simp [gradedFlag, b.mem_span_image, Finsupp.support_subset_iff]

theorem graded_invariant_iff (A : M →ₗ[R] M) :
    (∀ k, (gradedFlag b level k).map A ≤ gradedFlag b level k) ↔
    ∀ i j, level i < level j → LinearMap.toMatrix b b A j i = 0 := by
  have he (k : ℕ) : (gradedFlag b level k).map A ≤ gradedFlag b level k ↔
      ∀ i, level i < k → ∀ j, k ≤ level j → b.repr (A (b i)) j = 0 := by
    rw [Submodule.map_le_iff_le_comap]
    constructor
    · intro h i hi
      exact (mem_gradedFlag b level k _).mp (h (subset_span ⟨i, hi, rfl⟩))
    · intro h
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact (mem_gradedFlag b level k _).mpr (h i hi)
  simp only [he, LinearMap.toMatrix_apply]
  constructor
  · intro h i j hij
    exact h (level i + 1) i (by omega) j (by omega)
  · intro h k i hi j hj
    exact h i j (by omega)
end Matrices
