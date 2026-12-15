module

public import Matrices.PrescribedComplexHaar

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section

private theorem gl_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {j : X → Y} (hj : MeasurableEmbedding j) (μ : Measure Y)
    {w : Y → ℝ≥0∞} (hw : Measurable w)
    (hz : ∀ y, w y ≠ 0 → y ∈ Set.range j)
    (c : ℝ≥0∞) :
    MeasurePreserving j ((c • μ.withDensity w).comap j) (c • μ.withDensity w) := by
  refine ⟨hj.measurable,?_⟩
  rw [hj.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff,Measure.smul_apply,smul_eq_mul]
  apply mul_eq_zero_of_right
  rw [withDensity_apply_eq_zero hw]
  convert measure_empty (μ := μ) using 2
  exact Set.eq_empty_of_forall_notMem (fun y hy => hy.2 (hz y hy.1))

variable {a : ℕ}

theorem complexGL_mass (a : ℕ) :
    MeasurePreserving Units.val (complexGLHaar a) (complexHaar a) := by
  refine gl_mass complex_val_embedding _ measurable_complexWeight ?_ _
  intro M h
  change IsUnit M
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro hz
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hz
  simp [complexWeight,hz,ha] at h

theorem realGL_mass (ι : Type*) [Fintype ι] [DecidableEq ι] :
    MeasurePreserving Units.val (realGLHaar ι) (realHaar ι) := by
  have hh := gl_mass (real_val_embedding (ι := ι)) (matrixVolume ι ι)
    measurable_realWeight
  suffices hh' : ∀ M : Matrix ι ι ℝ, realWeight M ≠ 0 →
      M ∈ Set.range (Units.val : GL ι ℝ → Matrix ι ι ℝ) by
    simpa [realGLHaar,realHaar] using hh hh' 1
  intro M h
  change IsUnit M
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro hz
  have ha : Fintype.card ι ≠ 0 := by
    intro ht
    let _ := Fintype.card_eq_zero_iff.mp ht
    simp at hz
  simp [realWeight,hz,ha] at h

theorem complexGL_integral {F : Rows a → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ H, F (toRows H.val) ∂complexGLHaar a) =
      (2:ℝ≥0∞)^(a*a) * ∫⁻ H,cWeight H * F H ∂rowsVol a := by
  have hh := rows_preserving a
  have hm : Measurable (fun M => F (toRows M)) := hf.comp hh.measurable
  rw [← lintegral_map hm complex_val_embedding.measurable,
    (complexGL_mass a).map_eq,complexHaar,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ measurable_complexWeight hm]
  congr 1
  rw [← hh.map_eq,toRows_embedding.lintegral_map]
  apply lintegral_congr
  intro M
  change complexWeight M * F (toRows M) = cWeight (toRows M) * F (toRows M)
  rw [complexWeight,cWeight,← realForm,realForm_det,abs_of_nonneg (sq_nonneg ‖M.det‖),
    pow_mul,inv_pow ‖M.det‖ 2]

theorem realGL_integral {F : Dsq a → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ G, F G.val ∂realGLHaar (Dbl a)) =
      ∫⁻ G, dWeight G * F G ∂dblVol a := by
  rw [← lintegral_map hf real_val_embedding.measurable,(realGL_mass _).map_eq,
    realHaar,lintegral_withDensity_eq_lintegral_mul _ measurable_realWeight hf]
  apply lintegral_congr
  intro G
  simp [realWeight,dWeight,Dbl,two_mul]


theorem complex_arch_bound {F : Dsq a → ℝ≥0∞} (hf : Measurable F)
    {α β T : ℝ} (hb : β ≠ 0)
    (ht : ∀ G, F G ≠ 0 → G.det ≠ 0 ∧ phys α β G ≤ T)
    {C : ℝ≥0∞} (hc : ∀ G : Dsq a, G.det ≠ 0 →
      (∫⁻ H, F (G * realForm H.val) ∂complexGLHaar a) ≤ C) :
    (∫⁻ G, F G.val ∂realGLHaar (Dbl a)) ≤
      ((2*a).factorial : ℝ≥0∞) * (ENNReal.ofReal (2*(T/|β|))^(a*a) * C) := by
  let c : ℝ≥0∞ := 2^(a*a)
  have hc0 : c ≠ 0 := by unfold c;positivity
  have hc1 : c ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have h (e : Equiv.Perm (Dbl a)) (X Y : Sq a) (hy : Y.det ≠ 0) :
      (∫⁻ H, cWeight H * F ((sectionMat X Y * center H).submatrix e id) ∂rowsVol a) ≤ c⁻¹ * C := by
    let G := (sectionMat X Y).submatrix e id
    have hg : G.det ≠ 0 := by
      unfold G
      apply abs_ne_zero.mp
      rw [show |((sectionMat X Y).submatrix e id).det| = |(sectionMat X Y).det| from
        abs_det_submatrix_equiv_equiv e (Equiv.refl _) _,sectionMat,complex_orbit_chart_det]
      exact abs_ne_zero.mpr hy
    have hm : Measurable (fun H => F (G * center H)) :=
      hf.comp (measurable_rect_mul measurable_const measurable_center)
    have h' := hc G hg
    rw [← ENNReal.mul_le_mul_iff_right hc0 hc1,← mul_assoc,ENNReal.mul_inv_cancel hc0 hc1,one_mul]
    exact (complexGL_integral hm).symm.le.trans h'
  rw [realGL_integral hf]
  refine (complex_fibre_bound hf hb ht h).trans_eq ?_
  congr 1
  rw [ENNReal.ofReal_ofNat, mul_assoc, mul_left_comm c, ← mul_assoc c, ENNReal.mul_inv_cancel hc0 hc1,one_mul]

end
end Matrices.Prescribed
