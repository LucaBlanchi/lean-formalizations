module

public import Matrices.PrescribedRealization
public import Matrices.AdelicCanonicalHaar

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix MeasureTheory
noncomputable section

variable {a : ℕ}

def complexCoord (a : ℕ) : (Fin a → ℂ) ≃ₗ[ℝ] (Dbl a → ℝ) where
  toFun x := Sum.elim (fun i => (x i).re) (fun i => -(x i).im)
  invFun y := fun i => y (Sum.inl i) - y (Sum.inr i) * Complex.I
  left_inv x := by
    funext i
    apply Complex.ext <;> simp
  right_inv y := by
    funext j; rcases j with i|i <;> simp
  map_add' x y := by
    funext j; rcases j with i|i <;> simp [add_comm]
  map_smul' c x := by
    funext j; rcases j with i|i <;> simp

theorem complexCoord_mulVec (M : Csq a) (x : Fin a → ℂ) :
    complexCoord a (M *ᵥ x) = realForm M *ᵥ complexCoord a x := by
  rw [realForm,center,fromBlocks_mulVec]
  funext i
  rcases i with i|i <;>
    simp [complexCoord,toRows,Matrix.mulVec,dotProduct,Complex.re_sum,Complex.im_sum,
      Complex.mul_re,Complex.mul_im,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem complexCoord_smul (z : ℂ) (x : Fin a → ℂ) :
    complexCoord a (z • x) = complexRoot a z.re (-z.im) *ᵥ complexCoord a x := by
  rw [complexRoot,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    complexJ,fromBlocks_mulVec]
  funext i
  rcases i with i|i <;> simp [complexCoord,Complex.mul_re,Complex.mul_im,Matrix.neg_mulVec] <;> ring

theorem Realization.real (a : ℕ) (α : ℝ) :
    Realization (X-C α) a (realGLHaar (Fin a))
      (fun x : Fin a → ℝ => α • x) (fun h x => h.val *ᵥ x) := by
  refine ⟨Fin a,inferInstance,inferInstance,GL (Fin a) ℝ,inferInstance,realGLHaar (Fin a),
    inferInstance,_,realCentral _ α,LinearEquiv.refl _ _,id,Orbital.real _ _,
    MeasurePreserving.id _,?_,fun _ _ => rfl⟩
  intro x
  simp [realRoot,Matrix.smul_mulVec]

theorem Realization.complex (a : ℕ) (z : ℂ) (hz : z.im ≠ 0) :
    Realization (quadratic z.re (-z.im)) a (complexGLHaar a)
      (fun x : Fin a → ℂ => z • x) (fun h x => h.val *ᵥ x) := by
  refine ⟨Dbl a,inferInstance,inferInstance,GL (Fin a) ℂ,inferInstance,complexGLHaar a,
    inferInstance,_,complexCentral a _ _,complexCoord a,id,Orbital.complex _ _ _ (neg_ne_zero.mpr hz),
    MeasurePreserving.id _,complexCoord_smul z,fun h x => complexCoord_mulVec h.val x⟩

end
end Matrices.Prescribed
