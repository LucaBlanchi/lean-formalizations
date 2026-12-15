module

public import Matrices.PrescribedConjugated
public import Matrices.PrescribedCutStep

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module LinearMap Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (A : Mat n) {w : Columns n r}
    (hw : F.profile A = w) (ha : A.charpoly = F.poly)

theorem conjugated_aeval (p : ℚ[X]) (x : BlockIndex (F.dims w) → ℚ) :
    F.adapted A hw ha (aeval (F.conjugated A hw ha) p *ᵥ x) =
      aeval A.toLin' p (F.adapted A hw ha x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    simp [Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec]
  | add p q hp hq =>
    rw [map_add,map_add,Matrix.add_mulVec,map_add,hp,hq,LinearMap.add_apply]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul (aeval A.toLin'),aeval_X,aeval_X,← Matrix.mulVec_mulVec,
      ih,conjugated_apply,Module.End.mul_apply]
    rfl

theorem conjugated_flag (l : ℕ) (x : BlockIndex (F.dims w) → ℚ) :
    aeval (F.conjugated A hw ha) (F.flagPoly (cut w l)) *ᵥ x = 0 ↔
      ∀ s : Fin (countActive w),l ≤ s.val → ∀ i,x ⟨s,i⟩ = 0 := by
  rw [← F.adapted_flag A hw ha l x,flag,mem_ker,← conjugated_aeval]
  exact ((F.adapted A hw ha).map_eq_zero_iff).symm

end
end Matrices.Prescribed.Factors
