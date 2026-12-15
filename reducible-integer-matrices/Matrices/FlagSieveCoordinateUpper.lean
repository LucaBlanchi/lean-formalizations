module

public import Matrices.FlagSmallRadius
public import Matrices.GapDecay
public import Matrices.FlagSieveNumeric
public import Matrices.FlagCoordinateUpper
public import Matrices.FlagLogSmall
public import Matrices.EntryRadius

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section

variable {r : ℕ}

def badFlagCoordinateSlice (m : Fin r → ℕ) (L : ℝ) (t : ∀ i,Fin (m i) → ℝ)
    (u : ∀ i,UpperPair (m i) → ℝ) :=
  let R := flagNumericR (m := m) t u
  let S := fun i => (R i)⁻¹
  flagDetDensity (m := m) t * ((∏ i,localDensity (t i)) *
    ((∫⁻ x in flagCube m,badFlagSlice R S L x)*flagCrossDensity R S))

def badFlagCoordinateIntegral (d : Fin r → ℕ) (B D c T : ℝ) :=
  qrSphereMass (∑ i,flagSizes d i) *
    ∫⁻ t in flagLogRegion d T B D,∫⁻ u in flagUnitCube (flagSizes d),
      badFlagCoordinateSlice (flagSizes d) (c*T) t u

theorem badFlagCoordinateSlice_le (m : Fin r → ℕ) (L : ℝ)
    (t : ∀ i,Fin (m i) → ℝ) (u : ∀ i,UpperPair (m i) → ℝ) :
    badFlagCoordinateSlice m L t u ≤ flagCoordinateSlice m L t u := by
  unfold badFlagCoordinateSlice flagCoordinateSlice
  dsimp only
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply mul_le_mul_left
  exact lintegral_mono fun x => badFlagSlice_le _ _ _ x

private theorem integrate_slices (d : Fin r → ℕ) {T : ℝ}
    (S : Set (∀ i,Fin (d i+1) → ℝ)) (hS : MeasurableSet S)
    (F : (∀ i,Fin (d i+1) → ℝ) → (∀ i,UpperPair (d i+1) → ℝ) → ℝ≥0∞)
    {P : ℝ≥0∞} (hP : P ≠ ⊤)
    (h : ∀ t∈S,∀ u∈flagUnitCube (flagSizes d),F t u ≤ P*flagGapWeight d T t) :
    (∫⁻ t in S,∫⁻ u in flagUnitCube (flagSizes d),F t u) ≤
      P*(∫⁻ t in S,flagGapWeight d T t) := by
  rw [← lintegral_const_mul' _ _ hP]
  apply setLIntegral_mono' hS
  intro t ht
  calc
    _ ≤ ∫⁻ _u in flagUnitCube (flagSizes d),P*flagGapWeight d T t := by
      apply setLIntegral_mono' (measurable_flagUnitCube ..)
      intro u hu
      exact h t ht u hu
    _ = _ := by rw [setLIntegral_const,volume_flagUnitCube,mul_one]

open Filter

private theorem scale_bad_integral {P : ℝ≥0∞} (hP : P ≠ ⊤)
    (e r : ℕ) {T E : ℝ} (hT : 1 ≤ T) (_hE : 0 < E) :
    P * (ENNReal.ofReal T ^ e * ENNReal.ofReal (log T) ^ r * ENNReal.ofReal E) ≤
      ENNReal.ofReal ((P.toReal + 1) * T ^ e * (log T) ^ r * E) := by
  have ht := zero_le_one.trans hT
  have hl := log_nonneg hT
  simp only [ENNReal.ofReal_mul (show 0 ≤ (P.toReal + 1) * T ^ e * (log T) ^ r by positivity),
    ENNReal.ofReal_mul (show 0 ≤ (P.toReal + 1) * T ^ e by positivity),
    ENNReal.ofReal_mul (show 0 ≤ P.toReal + 1 by positivity),
    ENNReal.ofReal_pow ht, ENNReal.ofReal_pow hl]
  simp only [mul_assoc]
  apply mul_le_mul_left
  refine le_trans (ENNReal.ofReal_toReal hP).symm.le ?_
  exact ENNReal.ofReal_le_ofReal (by simp)

theorem bad_flag_coordinate_upper (d : Fin (r+1) → ℕ) {c B D : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ᶠ T : ℝ in atTop,
      badFlagCoordinateIntegral d B D c T ≤ ENNReal.ofReal
        (C * T ^ ((∑ i, flagSizes d i)^2-crossDegree (flagSizes d)) * (log T)^r *
          exp (-b*sqrt (log T))) := by
  obtain ⟨b,hb,hnum⟩ := flag_sieve_numeric d c hc
  obtain ⟨K,hK,hsmall⟩ := flag_log_region_bound d hB hD
  obtain ⟨J,hJ,hbig⟩ := flag_log_bad_region_bound d hB hD
  let m := flagSizes d
  let n := ∑ i, m i
  have hn : 0 < n := (show 0 < m 0 from Nat.succ_pos _).trans_le
    (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  let p := n^2-crossDegree m
  let η := 1/(4*(n:ℝ))
  have hη : 0 < η := by unfold η; positivity
  let K' := J * ((2*B+1)*3)
  have hK' : 0 < K' := by unfold K'; positivity
  let A := ENNReal.ofReal (exp ((n:ℝ)*D))
  let U := A * flagSieveCoeff d c
  let V := A * flagNumericCoeff d c
  let P := qrSphereMass n * (U * ENNReal.ofReal K + V * ENNReal.ofReal K')
  have hU : U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (flagSieveCoeff_ne_top d c)
  have hV : V ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (flagNumericCoeff_ne_top d c)
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top (qrSphereMass_ne_top _)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hU ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top⟩)
  refine ⟨P.toReal+1,b,by positivity,hb,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4*(n:ℝ)*log 2)),
    tendsto_log_atTop.eventually (eventually_ge_atTop
      (16*log (2 * (tuplePrimeThreshold m : ℝ)))),
    gap_tail_decay hη hb] with T ht hl hq ht'
  have ht0 := zero_le_one.trans ht
  have hlog := log_nonneg ht
  let a := log T/(4*(n:ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  let E := exp (-b*sqrt (log T))
  have hE : 0 < E := exp_pos _
  let Y := ENNReal.ofReal T ^ p * ENNReal.ofReal (log T) ^ r * ENNReal.ofReal E
  let S := flagLogRegion d T B D
  let W := flagSmallGaps d a
  let F := badFlagCoordinateSlice m (c*T)
  have hS : MeasurableSet S := flagLogRegion_measurable ..
  have hW : MeasurableSet W := flagSmallGaps_measurable ..
  have hdet (t) (ht' : t ∈ S) : flagDetDensity (m := m) t ≤ A :=
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht'.1) (Nat.cast_nonneg _)))
  have hgood : (∫⁻ t in S ∩ W, ∫⁻ u in flagUnitCube m, F t u) ≤ U * ENNReal.ofReal K * Y := by
    have hu : U * ENNReal.ofReal E * ENNReal.ofReal T ^ p ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hU ENNReal.ofReal_ne_top) (by finiteness)
    refine (integrate_slices d (T := T) _ (hS.inter hW) F hu ?_).trans ?_
    · intro t h u hu'
      refine (mul_le_mul' (hdet t h.1) (hnum ht hq t u (fun i => hu' i (Set.mem_univ _))
        h.1.2.2 (flag_small_entry_radius d ht hl t h.1 h.2))).trans_eq ?_
      unfold U flagGapWeight
      simp only [mul_assoc]
      rfl
    · have hsmall' := (lintegral_mono_set (Set.inter_subset_left (s := S) (t := W))).trans
        (hsmall ht)
      refine (mul_le_mul_right hsmall' _).trans_eq ?_
      rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_pow hlog]
      unfold Y
      ac_rfl
  have htail : (∫⁻ t in S \ W, ∫⁻ u in flagUnitCube m, F t u) ≤
      V * ENNReal.ofReal K' * Y := by
    have hv : V * ENNReal.ofReal T ^ p ≠ ⊤ := ENNReal.mul_ne_top hV (by finiteness)
    refine (integrate_slices d (T := T) _ (hS.diff hW) F hv ?_).trans ?_
    · intro t h u hu'
      refine (badFlagCoordinateSlice_le m _ t u).trans ?_
      refine (mul_le_mul' (hdet t h.1) (flag_numeric_bound d t u
        (fun i => hu' i (Set.mem_univ _)) h.1.2.2 hc ht)).trans_eq ?_
      unfold V flagGapWeight
      simp only [mul_assoc]
      rfl
    · have herror : 2*B*log T*T⁻¹ + exp (-a) ≤ (2*B+1)*3*E := by
        have h1 : -a = -η*log T := by unfold a η; ring
        rw [h1]
        have h2 : 0 ≤ log T*T⁻¹ := by positivity
        have h3 := exp_pos (-η*log T)
        change log T*T⁻¹ + exp (-η*log T) ≤ 3*E at ht'
        nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2*B+1 by positivity),
          h2,mul_nonneg hB h3.le]
      have hbb := (hbig ht ha).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herror hJ.le)
          (pow_nonneg hlog r)))
      refine (mul_le_mul_right hbb _).trans_eq ?_
      rw [← mul_assoc J, show J * ((2*B+1)*3) = K' from rfl,
        ENNReal.ofReal_mul (mul_pos hK' hE).le, ENNReal.ofReal_mul hK'.le,
        ENNReal.ofReal_pow hlog]
      unfold Y
      ac_rfl
  refine le_trans ?_ (scale_bad_integral hP p r ht hE)
  change qrSphereMass n * (∫⁻ t in S, ∫⁻ u in flagUnitCube m, F t u) ≤ P * Y
  rw [← lintegral_inter_add_sdiff _ S hW, show P = qrSphereMass n * (U * ENNReal.ofReal K + V * ENNReal.ofReal K') from rfl, mul_assoc, add_mul]
  exact mul_le_mul_right (add_le_add hgood htail) _

end
end Matrices
