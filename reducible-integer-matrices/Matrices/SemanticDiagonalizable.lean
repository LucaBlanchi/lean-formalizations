module

public import Matrices.PrescribedCorollary
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.FieldTheory.Separable

@[expose] public section

namespace Matrices.Prescribed
open Module Module.End Polynomial Filter
noncomputable section

/-- An endomorphism over ℂ is diagonalizable precisely when its eigenspaces span. -/
theorem semisimple_iff_eigenspaces_span {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    f.IsSemisimple ↔ (⨆ μ : ℂ, f.eigenspace μ) = ⊤ := by
  classical
  refine ⟨fun h => h.iSup_eigenspace_eq_top,fun h => ?_⟩
  let S := f.charpoly.roots.toFinset
  let p : ℂ[X] := ∏ μ ∈ S, (X - C μ)
  have hp : p.Separable :=
    (separable_prod_X_sub_C_iff' (s:=S) (f:=id)).mpr (fun _ _ _ _ he => he)
  apply isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← h]
  refine iSup_le fun μ x hx => ?_
  rw [LinearMap.mem_ker]
  by_cases hx0 : x = 0
  · rw [hx0,map_zero]
  have hv : f.HasEigenvector μ x := ⟨hx,hx0⟩
  have hm : μ ∈ S := Multiset.mem_toFinset.mpr ((mem_roots f.charpoly_monic.ne_zero).mpr
    ((hasEigenvalue_iff_isRoot_charpoly f μ).mp (hasEigenvalue_of_hasEigenvector hv)))
  have he : p.eval μ = 0 := by
    rw [show p = _ from (Finset.mul_prod_erase S (fun z => X - C z) hm).symm]
    simp
  rw [aeval_apply_of_hasEigenvector hv,he,zero_smul]

def notDiagonalizable {n : ℕ} (A : IntSquare n) : Prop :=
  (⨆ μ : ℂ, Module.End.eigenspace (A.map (Int.castRingHom ℂ)).toLin' μ) ≠ ⊤

theorem defective_iff_notDiagonalizable {n : ℕ} (A : IntSquare n) :
    defective A ↔ notDiagonalizable A :=
  not_congr (semisimple_iff_eigenspaces_span _)

theorem UniformBound.repeated_diagonalizable_asymptotic {n : ℕ} (u : UniformBound n)
    (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      T^((n:ℝ)^2-2*n+2-ε) ≤ ((boxWith n T notDiagonalizable).card:ℝ) ∧
      (boxWith n T notDiagonalizable).card ≤ (boxWith n T repeated).card ∧
      ((boxWith n T repeated).card:ℝ) ≤ T^((n:ℝ)^2-2*n+2+ε) := by
  have h : @notDiagonalizable n = @defective n :=
    funext fun A => propext (defective_iff_notDiagonalizable A).symm
  rw [h]
  exact u.repeated_asymptotic hn he

end
end Matrices.Prescribed
