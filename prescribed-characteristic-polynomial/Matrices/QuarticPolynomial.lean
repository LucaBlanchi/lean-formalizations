module

public import Matrices.QuarticCenter
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

namespace Matrices
open Polynomial
noncomputable section

theorem quartic_even_expand {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 4)
    (he : f.comp (-X) = f) :
    f = X^4 + C (f.coeff 2) * X^2 + C (f.coeff 0) := by
  have hh := f.as_sum_range_C_mul_X_pow' (n := 5) (by omega)
  have hc : f.coeff 4 = 1 := hd ▸ hm.coeff_natDegree
  norm_num [Finset.sum_range_succ,hc] at hh
  have ho (t : ℤ) : f.eval (-t) = f.eval t := by
    simpa [eval_comp] using congrArg (Polynomial.eval t) he
  have h1 := ho 1
  have h2 := ho 2
  rw [hh] at h1 h2
  norm_num at h1 h2
  have h₁ : f.coeff 1 = 0 := by linarith
  have h₃ : f.coeff 3 = 0 := by linarith
  exact hh.trans (by norm_num [h₁,h₃];ring)

def quarticB (A : IntSquare 4) := (quarticCenter A).charpoly.coeff 2
def quarticD (A : IntSquare 4) := (quarticCenter A).charpoly.coeff 0

theorem centeredEven_expand {A : IntSquare 4} (ha : CenteredEven A) :
    (quarticCenter A).charpoly = X^4 + C (quarticB A)*X^2 + C (quarticD A) :=
  quartic_even_expand (quarticCenter A).charpoly_monic (by simp) ha

theorem quartic_eval_center (A : IntSquare 4) (x : ℚ) :
    ((quarticCenter A).map (Int.castRingHom ℚ)).charpoly.eval (4*x - A.trace) =
    256 * (A.map (Int.castRingHom ℚ)).charpoly.eval x := by
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly]
  have he : Matrix.scalar (Fin 4) (4*x - (A.trace : ℚ)) -
        (quarticCenter A).map (Int.castRingHom ℚ) =
      (4:ℚ) • (Matrix.scalar (Fin 4) x - A.map (Int.castRingHom ℚ)) := by
    ext i j
    simp only [quarticCenter,Matrix.map_apply,Matrix.scalar_apply,Matrix.diagonal_apply,
      Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split <;> simp; ring
  rw [he,Matrix.det_smul,Fintype.card_fin]
  norm_num

theorem centeredEven_eval {A : IntSquare 4} (ha : CenteredEven A) (x : ℚ) :
    256 * (A.map (Int.castRingHom ℚ)).charpoly.eval x =
      (4*x-A.trace)^4 + (quarticB A : ℚ)*(4*x-A.trace)^2 + (quarticD A : ℚ) := by
  rw [← quartic_eval_center,Matrix.charpoly_map,centeredEven_expand ha]
  simp

end
end Matrices
