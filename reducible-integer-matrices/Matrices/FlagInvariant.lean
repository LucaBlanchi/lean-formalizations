module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section


namespace Matrices
open Module
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (b : Basis (Fin n) R M) (A : M →ₗ[R] M)

theorem flag_invariant_iff (k : Fin (n+1)) :
    (b.flag k).map A ≤ b.flag k ↔
    ∀ i j : Fin n, i.castSucc < k → k ≤ j.castSucc → LinearMap.toMatrix b b A j i = 0 := by
  simp only [LinearMap.toMatrix_apply]
  rw [Submodule.map_le_iff_le_comap, b.flag_le_iff]
  constructor
  · intro h i j hi hj
    exact (b.mem_flag_iff_repr_eq_zero.mp (h i hi)) j hj
  · intro h i hi
    exact b.mem_flag_iff_repr_eq_zero.mpr (fun j hj => h i j hi hj)

theorem partial_flag_invariant_iff {r : ℕ} (s : Fin r → Fin (n+1)) :
    (∀ a, (b.flag (s a)).map A ≤ b.flag (s a)) ↔
    ∀ a i j, i.castSucc < s a → s a ≤ j.castSucc → LinearMap.toMatrix b b A j i = 0 := by
  simp only [flag_invariant_iff]
end Matrices
