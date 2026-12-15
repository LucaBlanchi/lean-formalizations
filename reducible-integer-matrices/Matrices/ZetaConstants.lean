module

public import Matrices.LineAsymptotic
public import Matrices.BinaryFour
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section


namespace Matrices
open Real

variable {n : ℕ}

theorem realZetaNat_complex (hn : 1 < n) :
    (realZetaNat n : ℂ) = riemannZeta n := by
  rw [realZetaNat,Complex.ofReal_tsum,zeta_nat_eq_tsum_of_gt_one hn]
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast]

theorem realZetaNat_eq (hn : 1 < n) :
    realZetaNat n = (riemannZeta n).re := by
  rw [← realZetaNat_complex hn,Complex.ofReal_re]

theorem lineConstant_eq_zeta (hn : 1 < n) (b : Body) :
    lineConstant n b = ((n:ℝ)-1) * lineAngularMass n b / (2 * (riemannZeta n).re) := by
  rw [lineConstant,realZetaNat_eq hn]

theorem lineConstant_ball_eq_zeta (hn : 1 < n) :
    lineConstant n .ball =
      n * ((n:ℝ)-1) * planeBall n * planeBall (n^2-n+1) / (2 * (riemannZeta n).re) := by
  rw [lineConstant_ball (by omega),realZetaNat_eq hn]

theorem planeConstant_eq_zeta (hn : 2 < n) :
    planeConstant n = ((n:ℝ)-1) * π * planeBall n * planeBall (n-1) /
      (24 * (riemannZeta (↑(n-1 : ℕ))).re * (riemannZeta n).re) := by
  rw [planeConstant,realZetaNat_eq (by omega : 1 < n-1),realZetaNat_eq (by omega : 1 < n)]

theorem planeConstant_four_eq_zeta : planeConstant 4 = 15 / (2 * (riemannZeta 3).re) := by
  rw [planeConstant_four,realZetaNat_eq (by decide : 1 < 3)]
  norm_num

end Matrices
