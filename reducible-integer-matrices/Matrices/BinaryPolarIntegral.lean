module

public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Matrices.BinaryLatticeLimit
public import Matrices.BinaryPolarRadial
public import Matrices.PolarTwoColumns

@[expose] public section

namespace Matrices
open Real MeasureTheory Set Submodule Module Metric
open scoped ENNReal
noncomputable section

theorem lintegral_scale_axis {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x, F x) = ∫⁻ t, ENNReal.ofReal a * F (a*t) := by
  conv_lhs => rw [← Real.smul_map_volume_mul_left ha.ne']
  rw [lintegral_smul_measure,(measurableEmbedding_mulLeft₀ ha.ne').lintegral_map,
    abs_of_pos ha,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem lintegral_scale_positive {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0 : ℝ), F x) = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal a * F (a*t) := by
  rw [← lintegral_indicator measurableSet_Ioi,lintegral_scale_axis ha,← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro t
  simp [Set.indicator,mul_pos_iff_of_pos_left ha]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem lintegral_scale_line (u : sphere (0:E) 1) {a : ℝ} (ha : 0 < a)
    (F : (ℝ ∙ u.val) → ℝ≥0∞) :
    (∫⁻ p, F p) = ∫⁻ x, ENNReal.ofReal a * F ⟨(a*x) • u.val,smul_mem _ _ (mem_span_singleton_self _)⟩ := by
  let e : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u.val) := LinearIsometryEquiv.toSpanUnitSingleton u.val (norm_eq_of_mem_sphere u)
  rw [← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding F,
    lintegral_scale_axis ha]
  rfl

theorem lintegral_binary_polar (hd : 2 ≤ finrank ℝ E) {F : E × E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ a in Ioi (0 : ℝ), ∫⁻ x : ℝ, ∫⁻ v : sphere (0 : (ℝ ∙ u.val)ᗮ) 1,
        (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (2*finrank ℝ E - 1)) *
          ENNReal.ofReal (y ^ (finrank ℝ E - 2)) *
          F (a • u.val, (a*x) • u.val + (a*y) • (v.val : E)))
        ∂(volume : Measure (ℝ ∙ u.val)ᗮ).toSphere) ∂(volume : Measure E).toSphere := by
  rw [lintegral_polar_two_columns hd hF]
  apply lintegral_congr
  intro u
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  change 0 < a at ha
  rw [lintegral_scale_line u ha,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [lintegral_scale_positive ha,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  simp only [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have he : a^(finrank ℝ E-1) * a * a * (a*y)^(finrank ℝ E-2) =
      a^(2*finrank ℝ E-1) * y^(finrank ℝ E-2) := by
    rw [mul_pow,← mul_assoc,← pow_succ,← pow_succ,← pow_add]
    congr 2
    omega
  rw [← ENNReal.ofReal_mul (pow_nonneg ha.le _),← ENNReal.ofReal_mul (pow_nonneg ha.le _),← mul_assoc,← mul_assoc,he]

end
end Matrices

namespace Matrices
open Real MeasureTheory Set Submodule Module Metric
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ}

theorem measurable_binaryCut (w : PlaneWeight n) (Y : ℝ)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    Measurable (binaryCut Y false (pairWeight w)) := by
  classical
  have he : binaryCut Y false (pairWeight w) =
      {p : PlanePair n | binaryDomain Y p}.piecewise (pairWeight w) (fun _ => 0) := by
    funext p; simp [binaryCut,Set.piecewise]
  rw [he]
  refine ContinuousOn.measurable_piecewise (fun p h => (hc p h.1.area_pos).continuousWithinAt)
    continuous_zero.continuousOn ?_
  have hi {p : PlanePair n} : BinaryReduced p.1 p.2 ↔
      p.1 ≠ 0 ∧ 2 * |inner ℝ p.1 p.2| ≤ ‖p.1‖^2 ∧ ‖p.1‖ ≤ ‖p.2‖ :=
    ⟨fun h => ⟨h.nz,h.strip,h.length⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp only [binaryDomain,hi,binaryArea,Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | exact measurableSet_le (by fun_prop) (by fun_prop) | exact measurableSet_lt (by fun_prop) (by fun_prop) | exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet

theorem binaryCut_polar (w : PlaneWeight n) (Y : ℝ)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (x : ℝ) :
    ENNReal.ofReal (a ^ (2*n - 1)) * ENNReal.ofReal (y ^ (n - 2)) *
      ENNReal.ofReal (binaryCut Y false (pairWeight w) (a • u, (a*x) • u + (a*y) • v)) =
    binaryRadial n Y a x y * ENNReal.ofReal (w (span ℝ {u,v})) := by
  classical
  obtain ⟨he,hr⟩ := binary_polar_data hu hv ho ha hy x
  have hf : binaryDomain Y (a • u, (a*x) • u + (a*y) • v) ↔
      x ∈ Icc (-(1/2):ℝ) (1/2) ∧ y ∈ Ico (√(1-x^2)) Y ∧ a ≤ √(1/y) := by
    simp only [binaryDomain,hr,he,norm_smul,Real.norm_eq_abs,abs_of_pos ha,hu,mul_one,
      mul_comm Y (a^2),mul_lt_mul_iff_right₀ (sq_pos_of_pos ha),
      abs_le,mem_Icc,mem_Ico,sqrt_le_iff,hy.le,true_and,
      ← sq_le_sq₀ ha.le (sqrt_nonneg (1/y)),sq_sqrt (show 0 ≤ 1/y by positivity),le_div_iff₀ hy]
    have hi : 1 ≤ x^2+y^2 ↔ 1-x^2 ≤ y^2 := by constructor <;> intro h <;> linarith
    rw [hi]; tauto
  simp only [binaryCut,hf,Bool.false_eq_true,false_implies,and_true,binaryRadial,pairWeight,
    binary_span_shear ha hy]
  split <;> simp

def angleIntegral (w : PlaneWeight n) : ℝ≥0∞ :=
  ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (∫⁻ v : sphere (0 : (ℝ ∙ u.val)ᗮ) 1, ENNReal.ofReal (w (span ℝ {u.val,v.val.val}))
      ∂(volume : Measure (ℝ ∙ u.val)ᗮ).toSphere) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

theorem binary_angular_factor (hn : 2 ≤ n) (w : PlaneWeight n) {Y : ℝ} (hy : 1 ≤ Y)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    (∫⁻ p, ENNReal.ofReal (binaryCut Y false (pairWeight w) p)) =
      ENNReal.ofReal (1 / (2*(n:ℝ))) * ENNReal.ofReal (π/3 - 1/Y) * angleIntegral w := by
  let E := EuclideanSpace ℝ (Fin n)
  have hd : 2 ≤ finrank ℝ E := by simpa [E] using hn
  rw [lintegral_binary_polar hd (measurable_binaryCut w Y hc).ennreal_ofReal,
    angleIntegral,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← binary_radial_mass hn hy]
  apply lintegral_congr
  intro u
  have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
  let S := sphere (0 : (ℝ ∙ u.val)ᗮ) 1
  let A := fun v : S => ENNReal.ofReal (w (span ℝ {u.val,v.val.val}))
  have ho (v : S) : inner ℝ u.val v.val.val = 0 := v.val.property _ (mem_span_singleton_self _)
  have hv (v : S) : ‖v.val.val‖ = 1 := norm_eq_of_mem_sphere v
  have hm : Measurable A := by
    have hh : Continuous (fun v : S => pairWeight w (u.val,v.val.val)) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      exact (hc (u.val,v.val.val) (by simp [binaryArea,hu,hv,ho])).comp
        (f := fun v : S => (u.val,v.val.val)) (by fun_prop)
    exact hh.measurable.ennreal_ofReal
  have hx : Measurable (fun z : ℝ × ℝ => ∫⁻ y in Ioi (0 : ℝ), binaryRadial n Y z.1 z.2 y) :=
    ((measurable_binaryRadial n Y).comp (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
      (z.1.1,z.1.2,z.2)) by fun_prop)).lintegral_prod_right'
  rw [← lintegral_mul_const _ hx.lintegral_prod_right']
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have hx' := hx.comp (show Measurable (fun x : ℝ => (a,x)) by fun_prop)
  change 0 < a at ha
  rw [← lintegral_mul_const _ (show Measurable (fun x => ∫⁻ y in Ioi (0 : ℝ), binaryRadial n Y a x y) from hx')]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro v
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy'
  simp only [E,finrank_euclideanSpace_fin]
  exact binaryCut_polar w Y hu (hv v) (ho v) ha hy' x

end
end Matrices
