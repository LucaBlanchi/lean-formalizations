module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section


namespace Matrices
open MeasureTheory Metric Module
open scoped ENNReal

/-- Product of the angular masses in the successive spaces of a square QR decomposition. -/
noncomputable def qrSphereMass : ℕ → ℝ≥0∞
  | 0 => 1
  | n+1 => ((n+1 : ℕ) : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) *
      qrSphereMass n

@[simp] theorem qrSphereMass_zero : qrSphereMass 0 = 1 := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem volume_unit_ball_of_finrank (hd : finrank ℝ E = n) :
    volume (ball (0 : E) 1) = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  subst n
  rw [← ((stdOrthonormalBasis ℝ E).measurePreserving_repr_symm).measure_preimage
    measurableSet_ball.nullMeasurableSet, LinearIsometryEquiv.preimage_ball]
  simp

theorem qrSphereMass_succ (hd : finrank ℝ E = n+1) :
    qrSphereMass (n+1) = ((n+1 : ℕ) : ℝ≥0∞) * volume (ball (0 : E) 1) * qrSphereMass n := by
  rw [volume_unit_ball_of_finrank hd, qrSphereMass]

theorem qrSphereMass_pos (k : ℕ) : 0 < qrSphereMass k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qrSphereMass]
    rw [ENNReal.mul_pos_iff, ENNReal.mul_pos_iff]
    exact ⟨⟨by positivity, measure_ball_pos _ _ one_pos⟩, ih⟩

theorem qrSphereMass_ne_top (k : ℕ) : qrSphereMass k ≠ ∞ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qrSphereMass]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_ne_top) ih

theorem qrSphereMass_lt_top (k : ℕ) : qrSphereMass k < ∞ :=
  lt_top_iff_ne_top.mpr (qrSphereMass_ne_top k)

end Matrices
