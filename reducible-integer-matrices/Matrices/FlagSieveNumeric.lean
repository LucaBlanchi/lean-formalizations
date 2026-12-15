module

public import Matrices.FlagSieveBox

@[expose] public section


namespace Matrices
open Matrix Real Finset MeasureTheory
open scoped ENNReal
noncomputable section

variable {r : ℕ} {m : Fin r → ℕ}

open scoped Classical in
def badFlagTerm (R S : FlagDiagonal m ℝ) (L : ℝ) (B : FlagDiagonal m ℤ)
    (x : ∀ a, UpperEntries m ℝ a) : ℝ≥0∞ :=
  if FullJointGalois m (fun i => (B i).charpoly) then 0 else flagSliceTerm R S L B x

def badFlagSlice (R S : FlagDiagonal m ℝ) (L : ℝ) (x : ∀ a, UpperEntries m ℝ a) : ℝ≥0∞ :=
  ∑' B : FlagDiagonal m ℤ, badFlagTerm R S L B x

theorem badFlagSlice_le (R S : FlagDiagonal m ℝ) (L : ℝ) (x : ∀ a, UpperEntries m ℝ a) :
    badFlagSlice R S L x ≤ flagSliceCount R S L x := by
  apply ENNReal.tsum_le_tsum
  intro B
  unfold badFlagTerm
  split
  · exact zero_le
  · exact le_rfl

theorem bad_flag_slice_integral {R S : FlagDiagonal m ℝ} {L C : ℝ}
    (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (hL : 0 < L)
    (hc : ∀ s : Finset (FlagDiagonal m ℤ),
      (∀ B ∈ s, ∀ i, frob (R i * (B i).map Int.cast * S i) ≤ L) →
      (∀ B ∈ s, ¬FullJointGalois m (fun i => (B i).charpoly)) → (s.card : ℝ) ≤ C) :
    (∫⁻ x in flagCube m, badFlagSlice R S L x) * flagCrossDensity R S ≤
      ENNReal.ofReal C * flagCrossMass m L := by
  classical
  let _ : ∀ i, Countable (Matrix (Fin (m i)) (Fin (m i)) ℤ) := fun i =>
    inferInstanceAs (Countable (Fin (m i) → Fin (m i) → ℤ))
  let P (B : FlagDiagonal m ℤ) := (∀ i, frob (R i * (B i).map Int.cast * S i) ≤ L) ∧
     ¬FullJointGalois m (fun i => (B i).charpoly)
  have hme (B : FlagDiagonal m ℤ) : Measurable (badFlagTerm R S L B) := by
    unfold badFlagTerm
    split_ifs
    · exact measurable_const
    · exact measurable_flagSliceTerm R S L B
  have ht (B : FlagDiagonal m ℤ) :
      (∫⁻ x in flagCube m, badFlagTerm R S L B x) * flagCrossDensity R S ≤
        if P B then flagCrossMass m L else 0 := by
    by_cases h : FullJointGalois m (fun i => (B i).charpoly)
    · simp [badFlagTerm,h]
    simp only [badFlagTerm,ite_eq_right h]
    refine (flag_slice_term_integral hR hS hL B).trans ?_
    by_cases hh : ∀ i, frob (R i * (B i).map Int.cast * S i) ≤ L
    · have h1 (i) : frobIndicator L (R i * (B i).map Int.cast * S i) = 1 :=
        by simp [frobIndicator, Set.indicator, hh i]
      simp [h1,P,hh,h]
    · push Not at hh
      obtain ⟨i,hi⟩ := hh
      rw [prod_eq_zero (mem_univ i) (by simp [frobIndicator, Set.indicator,hi.not_ge]), zero_mul]
      exact zero_le
  unfold badFlagSlice
  rw [lintegral_tsum (f := badFlagTerm R S L) (fun B => (hme B).aemeasurable),
      ← ENNReal.tsum_mul_right]
  refine (ENNReal.tsum_le_tsum ht).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h := ENNReal.ofReal_le_ofReal (hc (s.filter P) (fun _ hb => (mem_filter.mp hb).2.1)
    (fun _ hb => (mem_filter.mp hb).2.2))
  rw [ENNReal.ofReal_natCast] at h
  exact mul_le_mul_left h _

end
end Matrices



namespace Matrices
open Matrix Real Finset MeasureTheory
open scoped ENNReal
noncomputable section

variable {r : ℕ}

def sieveEntry (d : Fin r → ℕ) (c : ℝ) (i : Fin r) :=
  entryFactor (d i + 1) (2 ^ d i) c

def sieveBoxConstant (d : Fin r → ℕ) (c : ℝ) :=
  ((∏ i, (flagSizes d i).factorial : ℕ) : ℝ) *
    3 ^ (∑ i, flagSizes d i ^ 2) * ∏ i, sieveEntry d c i ^ (flagSizes d i ^ 2)

theorem sieveBoxConstant_nonneg (d : Fin r → ℕ) (c : ℝ) : 0 ≤ sieveBoxConstant d c :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ =>
    pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

def flagSieveCoeff (d : Fin r → ℕ) (c : ℝ) :=
  (∏ i, ENNReal.ofReal ((2:ℝ)^d i) ^ (flagSizes d i ^ 2)) *
    ENNReal.ofReal (sieveBoxConstant d c) * flagCrossMass (flagSizes d) c

theorem flagSieveCoeff_ne_top (d : Fin r → ℕ) (c : ℝ) : flagSieveCoeff d c ≠ ⊤ := by
  unfold flagSieveCoeff flagCrossMass
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.prod_ne_top fun _ _ => by finiteness) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (by finiteness) (ENNReal.prod_ne_top fun _ _ => frob_unit_volume_finite))

theorem flag_sieve_numeric (d : Fin r → ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ {T : ℝ}, 1 ≤ T →
      16 * log (2 * (tuplePrimeThreshold (flagSizes d) : ℝ)) ≤ log T →
      ∀ (t : ∀ i, Fin (d i+1) → ℝ) (u : ∀ i, UpperPair (d i+1) → ℝ),
      (∀ i p, |u i p| ≤ 1/2) →
      (∀ i (j l : Fin (d i+1)), j.val+1=l.val → sqrt 3/2*exp (t i j) ≤ exp (t i l)) →
      (∀ i j l, T^((1:ℝ)/4) ≤ T * (exp (t i l) / exp (t i j))) →
      let R := flagNumericR (m := flagSizes d) t u
      let S := fun i => (R i)⁻¹
      (∏ i, localDensity (t i)) *
        ((∫⁻ x in flagCube (flagSizes d), badFlagSlice R S (c*T) x) * flagCrossDensity R S) ≤
      flagSieveCoeff d c * ENNReal.ofReal (exp (-b * sqrt (log T))) *
        ENNReal.ofReal T ^ ((∑ i, flagSizes d i)^2-crossDegree (flagSizes d)) *
        ∏ i, ENNReal.ofReal (gapWeight T (gapCoordinates (d i) (t i)).2) := by
  obtain ⟨b,hb,hbox⟩ := tuple_box_decay (flagSizes d)
  refine ⟨b,hb,?_⟩
  intro T hT hl t u hu hg hw R S
  have ht := zero_lt_one.trans_le hT
  let m := flagSizes d
  let N := ∑ i, m i ^ 2
  let W (i : Fin r) (j l : Fin (m i)) := sieveEntry d c i * T * (exp (t i l) / exp (t i j))
  have hW (i j l) : T ^ ((1:ℝ)/4) ≤ W i j l := by
    refine (hw i j l).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_left ht.le (le_max_left _ _)
  have he (i) := diagonal_sieve_data (t i) (u i) (hu i) (hg i) hc hT
  have hh (s : Finset (FlagDiagonal (flagSizes d) ℤ))
      (hs : ∀ B ∈ s, ∀ i, frob (R i * (B i).map Int.cast * S i) ≤ c*T)
      (ha : ∀ B ∈ s, ¬FullJointGalois (flagSizes d) (fun i => (B i).charpoly)) :
      (s.card : ℝ) ≤ sieveBoxConstant d c * exp (-b * sqrt (log T)) * T ^ N := by
    refine (hbox ht hl s W hW (fun B hB i => (he i).2 (B i) (hs B hB i)) ha).trans_eq ?_
    have hw' (i) : (∏ j, ∏ l, W i j l) =
        sieveEntry d c i ^ (flagSizes d i ^ 2) * T ^ (flagSizes d i ^ 2) :=
      diagonal_width_product (t i) _ _
    rw [show (∏ i, ∏ j, ∏ l, W i j l) = ∏ i, sieveEntry d c i ^ (flagSizes d i ^ 2) * T ^ (flagSizes d i ^ 2) from prod_congr rfl (fun i _ => hw' i)]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    dsimp only [sieveBoxConstant,N,m]
    ring
  have hr (i) : (R i).det ≠ 0 := by
    apply abs_pos.mp
    rw [show R i = diagonal (exp ∘ t i) * unitUpper (u i) from rfl,
      diagonal_unitUpper_abs_det (a := exp ∘ t i) (fun _ => exp_pos _)]
    exact prod_pos fun _ _ => exp_pos _
  have hs (i) : (S i).det ≠ 0 := by
    rw [show S i = (R i)⁻¹ from rfl, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (hr i)
  refine (mul_le_mul_right (bad_flag_slice_integral hr hs (mul_pos hc ht) hh) _).trans ?_
  refine (mul_le_mul_left (prod_le_prod (fun i _ => (he i).1)) _).trans_eq ?_
  have h0 := sieveBoxConstant_nonneg d c
  rw [prod_mul_distrib, ENNReal.ofReal_mul (mul_nonneg h0 (exp_pos _).le),
    ENNReal.ofReal_mul h0, ENNReal.ofReal_pow ht.le, flagCrossMass_scale _ hc,
    ← sum_sq_add_crossDegree, pow_add, flagSieveCoeff]
  dsimp only [m,N,flagSizes]
  ac_rfl

end
end Matrices

