module

public import Matrices.PlaneSectionLimit

@[expose] public section


namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped ENNReal Topology
noncomputable section

def planeWindow (n : ℕ) := {p : PlanePair n | binaryDomain 2 p}

theorem planeWindow_measurable (n : ℕ) : MeasurableSet (planeWindow n) := by
  have hi {p : PlanePair n} : BinaryReduced p.1 p.2 ↔
      p.1 ≠ 0 ∧ 2 * |inner ℝ p.1 p.2| ≤ ‖p.1‖^2 ∧ ‖p.1‖ ≤ ‖p.2‖ :=
    ⟨fun h => ⟨h.nz,h.strip,h.length⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp only [planeWindow,binaryDomain,hi,binaryArea,Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | exact measurableSet_le (by fun_prop) (by fun_prop) | exact measurableSet_lt (by fun_prop) (by fun_prop) | exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet

structure PlaneSpace (n : ℕ) where
  carrier : Submodule ℝ (RealVector n)
  dim : finrank ℝ carrier = 2

variable {n : ℕ}

def planeFromPair (p : planeWindow n) : PlaneSpace n :=
  ⟨span ℝ {p.val.1,p.val.2},binaryArea_rank p.property.1.area_pos⟩

instance : MeasurableSpace (PlaneSpace n) :=
  MeasurableSpace.map planeFromPair (inferInstance : MeasurableSpace (planeWindow n))

theorem planeFromPair_measurable : Measurable (planeFromPair (n := n)) := fun _ h => h

def rawPlaneMeasure (n : ℕ) :=
  (volume.comap (Subtype.val : planeWindow n → PlanePair n)).map planeFromPair

def planeProbability (n : ℕ) :=
  (rawPlaneMeasure n Set.univ)⁻¹ • rawPlaneMeasure n

theorem planeFromPair_weight_measurable (w : PlaneWeight n)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    Measurable (fun P : PlaneSpace n => w P.carrier) := by
  have ht : Continuous (fun p : planeWindow n => pairWeight w p.val) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hc p.val p.property.1.area_pos).comp continuous_subtype_val.continuousAt
  exact fun _ h => ht.measurable h

theorem integral_rawPlaneMeasure (w : PlaneWeight n)
    (_hw : ∀ W, 0 ≤ w W)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    (∫ P, w P.carrier ∂rawPlaneMeasure n) = pairIntegral 2 w := by
  classical
  have hh : binaryCut 2 false (pairWeight w) = (planeWindow n).indicator (pairWeight w) := by
    funext p
    by_cases h : binaryDomain 2 p <;> simp [binaryCut,planeWindow,Set.indicator,h]
  rw [rawPlaneMeasure,integral_map planeFromPair_measurable.aemeasurable
    (planeFromPair_weight_measurable w hc).aestronglyMeasurable,pairIntegral,hh,
    integral_indicator (planeWindow_measurable _)]
  exact integral_subtype_comap (planeWindow_measurable _) (pairWeight w)

theorem planeIntegral_formula (hn : 2 ≤ n) (w : PlaneWeight n) (hw : ∀ W, 0 ≤ w W)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    (∫ P, w P.carrier ∂rawPlaneMeasure n) = (1/(2*(n:ℝ)) * (π/3 - 1/2)) * (angleIntegral w).toReal := by
  have hp : 0 ≤ π/3 - 1/2 := by linarith [pi_gt_three]
  have hh : 0 ≤ᵐ[volume] binaryCut 2 false (pairWeight w) := by
    apply Eventually.of_forall
    intro p
    unfold binaryCut
    split
    · exact hw _
    · exact le_rfl
  rw [integral_rawPlaneMeasure w hw hc, pairIntegral,
    integral_eq_lintegral_of_nonneg_ae hh (measurable_binaryCut w 2 hc).aestronglyMeasurable,
    binary_angular_factor hn w (by norm_num : (1:ℝ) ≤ 2) hc,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (by positivity)]

theorem rawPlaneMeasure_pos (hn : 2 ≤ n) :
    0 < (rawPlaneMeasure n Set.univ).toReal := by
  have hh := planeIntegral_formula hn (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => continuousAt_const)
  have he := planeAverage_const hn zero_le_one
  have hp : 0 < π/3 - 1/2 := by linarith [pi_gt_three]
  have h₀ : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have h₁ := planeBall_pos n
  have h₂ := planeBall_pos (n-1)
  have h₃ : 0 < (n:ℝ)-1 := by linarith
  rw [planeAverage,div_eq_iff (by positivity),one_mul] at he
  rw [integral_const,smul_eq_mul,mul_one,he,measureReal_def] at hh
  rw [hh]
  positivity

theorem planeProbability_isProbability (hn : 2 ≤ n) : IsProbabilityMeasure (planeProbability n) := by
  obtain ⟨h₁,h₂⟩ := ENNReal.toReal_pos_iff.mp (rawPlaneMeasure_pos hn)
  constructor
  rw [planeProbability,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h₁.ne' h₂.ne]

theorem planeAverage_eq_integral (hn : 2 ≤ n) (w : PlaneWeight n) (hw : ∀ W, 0 ≤ w W)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    planeAverage w = ∫ P, w P.carrier ∂planeProbability n := by
  have hh := planeIntegral_formula hn (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => continuousAt_const)
  have he := planeAverage_const hn zero_le_one
  have hp : 0 < π/3 - 1/2 := by linarith [pi_gt_three]
  have h₀ : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have h₁ := planeBall_pos n
  have h₂ := planeBall_pos (n-1)
  have h₃ : 0 < (n:ℝ)-1 := by linarith
  rw [planeAverage,div_eq_iff (by positivity),one_mul] at he
  rw [integral_const,smul_eq_mul,mul_one,he,measureReal_def] at hh
  rw [planeProbability,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,hh,
    planeIntegral_formula hn w hw hc,planeAverage]
  field_simp
  rw [mul_div_cancel_right₀ _ (show (2:ℝ)*π-3 ≠ 0 by linarith [pi_gt_three])]

end
end Matrices
