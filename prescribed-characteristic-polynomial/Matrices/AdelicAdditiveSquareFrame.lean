module

public import Matrices.AdelicAdditiveRectangularRank

@[expose] public section

namespace Matrices
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def squareFrameEquiv : GL (Fin n) K ≃ RationalFrame K n n where
  toFun g := ⟨g.val, g.inv, g.inv_val⟩
  invFun M := ⟨M.val, M.property.choose, mul_eq_one_comm.mp M.property.choose_spec, M.property.choose_spec⟩
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

theorem rectangularSum_square (g h : AdelicGL K n) (f : RectAdelic K n n → ℝ≥0∞) :
    rectangularSum g h f = ENNReal.ofReal (adelicAdditiveModule g / adelicAdditiveModule h)^n *
      (∑' z : GL (Fin n) K, f (g * principalGLMap (𝓞 K) K n z * h⁻¹).val) := by
  unfold rectangularSum
  rw [← squareFrameEquiv.tsum_eq,← mul_pow]
  change _ = ENNReal.ofReal ((adelicImageVolume g).toReal / (adelicImageVolume h).toReal)^n * _
  rw [← ENNReal.toReal_div, ENNReal.ofReal_toReal
    (ENNReal.div_ne_top (adelicImageVolume_ne_top g) (adelicImageVolume_ne_zero h)), div_eq_mul_inv]
  rfl

end
end Matrices
