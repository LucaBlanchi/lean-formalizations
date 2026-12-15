module

public import Matrices.BinaryAngularLimit
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section


namespace Matrices
open Real MeasureTheory Metric

theorem planeBall_three : planeBall 3 = π * 4 / 3 := by
  rw [planeBall,measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.ofReal_one,
    one_pow,one_mul,ENNReal.toReal_ofReal (by positivity)]

theorem planeBall_four : planeBall 4 = π ^ 2 / 2 := by
  rw [planeBall,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp),
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

theorem planeConstant_four : planeConstant 4 = 15 / (2 * realZetaNat 3) := by
  have he : realZetaNat 4 = π ^ 4 / 90 := hasSum_zeta_four.tsum_eq
  rw [planeConstant,planeBall_four,show 4-1 = (3:ℕ) by decide,planeBall_three,he]
  have h := realZetaNat_pos (n := 3) (by decide)
  norm_num
  field_simp
  ring

end Matrices
