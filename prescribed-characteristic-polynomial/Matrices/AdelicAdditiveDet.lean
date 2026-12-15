module

public import Matrices.AdelicAdditiveDetTail
public import Matrices.AdelicAdditivePatch
public import Matrices.AdelicAdditiveShear

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem adelicAdditiveModule_det (g : AdelicGL K n) :
    adelicAdditiveModule g = adelicScalarModule (GeneralLinearGroup.det g) := by
  let S : Subgroup (AdelicGL K n) := {
    carrier := {x | adelicAdditiveModule x = adelicScalarModule (GeneralLinearGroup.det x)}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq,map_mul] at *
      rw [ha,hb]
    inv_mem' := by
      intro a ha
      simp only [Set.mem_ofPred_eq] at *
      apply mul_left_cancel₀ (adelicAdditiveModule_pos a).ne'
      rw [← map_mul,mul_inv_cancel,map_one,ha,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one] }
  have hd : ∀ u, additiveDiag u ∈ S := adelicAdditiveModule_diagonal
  have ht : ∀ i j hij c, additiveShear i j hij c ∈ S := by
    intro i j hij c
    have hh : GeneralLinearGroup.det (additiveShear i j hij c) = 1 := by
      apply Units.ext
      exact det_transvection_of_ne i j hij c
    change adelicAdditiveModule (additiveShear i j hij c) =
      adelicScalarModule (GeneralLinearGroup.det _)
    rw [additiveShear_character _ adelicAdditiveModule_pos,hh,map_one]
  exact additive_patch (additiveGLAt n) (additiveTail n) S
    (fun x hx => (additiveTail_module x hx).trans (additiveTail_det x hx).symm)
    (additiveGLAt_lift S hd ht) g (additiveTail_bad g)

end
end Matrices
