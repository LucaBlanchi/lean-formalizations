module

public import Matrices.FlagNumericBound
public import Matrices.FlagLogRegion
public import Matrices.LogCoordinateSplit
public import Matrices.QRSphereMass

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section

variable {r : ℕ}

def flagUnitCube (m : Fin r → ℕ) : Set (∀ i, UpperPair (m i) → ℝ) :=
  Set.univ.pi fun i => {u : UpperPair (m i) → ℝ | ∀ p, |u p| ≤ 1 / 2}

theorem measurable_flagUnitCube (m : Fin r → ℕ) : MeasurableSet (flagUnitCube m) :=
  MeasurableSet.univ_pi fun _ => upperCube_measurable _

theorem volume_flagUnitCube (m : Fin r → ℕ) : volume (flagUnitCube m) = 1 := by
  rw [flagUnitCube,volume_pi_pi]
  exact Finset.prod_eq_one fun _ _ => volume_upperCube _

def flagDetDensity {m : Fin r → ℕ} (t : ∀ i, Fin (m i) → ℝ) :=
  ENNReal.ofReal (exp (((∑ i, m i : ℕ) : ℝ) * (∑ i, ∑ j, t i j)))

def flagCoordinateSlice (m : Fin r → ℕ) (L : ℝ) (t : ∀ i, Fin (m i) → ℝ)
    (u : ∀ i, UpperPair (m i) → ℝ) :=
  let R := flagNumericR (m := m) t u
  let S := fun i => (R i)⁻¹
  flagDetDensity (m := m) t * ((∏ i, localDensity (t i)) *
    ((∫⁻ x in flagCube m, flagSliceCount R S L x) * flagCrossDensity R S))

def flagCoordinateIntegral (d : Fin r → ℕ) (B D c T : ℝ) :=
  qrSphereMass (∑ i, flagSizes d i) *
    ∫⁻ t in flagLogRegion d T B D, ∫⁻ u in flagUnitCube (flagSizes d),
      flagCoordinateSlice (flagSizes d) (c*T) t u

private theorem scale_log_integral {P : ℝ≥0∞} (hp : P ≠ ⊤)
    {K T : ℝ} (hk : 0 < K) (ht : 1 ≤ T) (n r : ℕ) :
    P * ENNReal.ofReal T ^ n * ENNReal.ofReal (K * (log T)^r) ≤
      ENNReal.ofReal ((P.toReal * K + 1) * T ^ n * (log T)^r) := by
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.ofReal_mul hk.le, ENNReal.ofReal_mul (show 0 ≤ (P.toReal*K+1)*T^n by positivity),
    ENNReal.ofReal_mul (show 0 ≤ P.toReal*K+1 by positivity), ENNReal.ofReal_pow ht0]
  rw [← mul_assoc, mul_right_comm P]
  apply mul_le_mul_left
  apply mul_le_mul_left
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show P.toReal * K ≤ P.toReal * K + 1 by linarith))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp]

/-- The integral in block coordinates, with all diagonal and strictly upper
integral entries summed and the total log determinant bounded. -/
theorem flag_coordinate_upper (d : Fin (r+1) → ℕ) {c B D : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → flagCoordinateIntegral d B D c T ≤
      ENNReal.ofReal (C * T ^ ((∑ i, flagSizes d i)^2-crossDegree (flagSizes d)) * (log T)^r) := by
  obtain ⟨K,hK,hl⟩ := flag_log_region_bound d hB hD
  let m := flagSizes d
  let n := ∑ i, m i
  let p := n^2-crossDegree m
  let A := ENNReal.ofReal (exp ((n : ℝ)*D))
  let P := qrSphereMass n * (A * flagNumericCoeff d c)
  have hf : A * flagNumericCoeff d c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (flagNumericCoeff_ne_top d c)
  have hp : P ≠ ⊤ := ENNReal.mul_ne_top (qrSphereMass_ne_top n) hf
  refine ⟨P.toReal*K+1, by positivity, ?_⟩
  intro T ht
  refine le_trans ?_ (scale_log_integral hp hK ht p r)
  unfold flagCoordinateIntegral P
  rw [mul_assoc (qrSphereMass _) _ (ENNReal.ofReal T ^ p), mul_assoc (qrSphereMass _)]
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right (hl ht) _)
  have hfin : A * flagNumericCoeff d c * ENNReal.ofReal T ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top hf (by finiteness)
  rw [← lintegral_const_mul' _ _ hfin]
  apply setLIntegral_mono' (flagLogRegion_measurable ..)
  intro t ht'
  have ha : flagDetDensity (m := m) t ≤ A := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht'.1) (Nat.cast_nonneg _)))
  let Z := A * flagNumericCoeff d c * ENNReal.ofReal T ^ p * flagGapWeight d T t
  refine le_trans (b := ∫⁻ _u in flagUnitCube m, Z) ?_
    (by rw [setLIntegral_const, volume_flagUnitCube, mul_one])
  apply setLIntegral_mono' (measurable_flagUnitCube m)
  intro u hu
  refine (mul_le_mul' ha (flag_numeric_bound d t u
    (fun i => hu i (Set.mem_univ _)) ht'.2.2 hc ht)).trans_eq ?_
  unfold Z flagGapWeight
  rw [← mul_assoc, ← mul_assoc]

end
end Matrices
