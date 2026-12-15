module

public import Matrices.PrescribedCentral

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section


def realRoot (ι : Type) [DecidableEq ι] (α : ℝ) : Matrix ι ι ℝ := α • 1

def complexRoot (a : ℕ) (α β : ℝ) : Dsq a := α • 1 + β • complexJ a

def realCentral (ι : Type) [Fintype ι] [DecidableEq ι] (α : ℝ) :
    Central (realRoot ι α) (GL ι ℝ) where
  act := Units.val
  meas := real_val_embedding.measurable
  regular H := isUnit_iff_ne_zero.mp (H.val.isUnit_iff_isUnit_det.mp H.isUnit)
  comm H := by simp [realRoot]

def complexCentral (a : ℕ) (α β : ℝ) : Central (complexRoot a α β) (GL (Fin a) ℂ) where
  act H := realForm H.val
  meas := measurable_center.comp (toRows_embedding.measurable.comp complex_val_embedding.measurable)
  regular H := by
    have hh := isUnit_iff_ne_zero.mp (H.val.isUnit_iff_isUnit_det.mp H.isUnit)
    rw [realForm_det];positivity
  comm H := by
    rw [complexRoot,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
    simp [realForm,center,complexJ,fromBlocks_multiply]

theorem realCentral_bound (ι : Type) [Fintype ι] [DecidableEq ι] (α T : ℝ) :
    (realCentral ι α).bound (realGLHaar ι) T 1 := by
  intro F hf _ c hc
  rw [one_mul,← (realGL_mass ι).lintegral_comp hf]
  simpa [realCentral] using hc 1 (by simp)

theorem complexCentral_bound (a : ℕ) (α β T : ℝ) (hb : β ≠ 0) :
    (complexCentral a α β).bound (complexGLHaar a) T
      (((2*a).factorial : ℝ≥0∞) * ENNReal.ofReal (2*(T/|β|))^(a*a)) := by
  intro F hf hz c hc
  rw [← (realGL_mass _).lintegral_comp hf,mul_assoc]
  refine complex_arch_bound (α := α) hf hb ?_ hc
  intro G hG
  obtain ⟨hg,h⟩ := hz G hG
  refine ⟨hg,?_⟩
  have he : phys α β G = frob (orb (complexRoot a α β) G) := by
    rw [phys,orb,complexRoot,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hg)]
  exact he.le.trans h

end
end Matrices.Prescribed
