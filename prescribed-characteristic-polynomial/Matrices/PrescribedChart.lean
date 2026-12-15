module

public import Matrices.BlockMeasurable
public import Matrices.ComplexChartJacobian
public import Matrices.ComplexInversion
public import Matrices.ComplexFrame
public import Matrices.ComplexChartVolume
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace Matrices.Prescribed

open Matrix

noncomputable section

abbrev Dbl (a : ℕ) := Fin a ⊕ Fin a
abbrev Rows (a : ℕ) := Matrix (Fin a) (Dbl a) ℝ
abbrev Sq (a : ℕ) := Matrix (Fin a) (Fin a) ℝ
abbrev Dsq (a : ℕ) := Matrix (Dbl a) (Dbl a) ℝ

variable {a : ℕ}

def center (H : Rows a) : Dsq a :=
  fromBlocks H.toCols₁ H.toCols₂ (-H.toCols₂) H.toCols₁

def sectionMat (X Y : Sq a) : Dsq a := fromBlocks 1 0 X Y

theorem chart_rows (H : Rows a) (X Y : Sq a) :
    sectionMat X Y * center H = fromRows H (fromCols X Y * center H) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [sectionMat,center,fromBlocks_multiply,fromCols_mul_fromBlocks]

private theorem extend_rows (f : Fin a → Dbl a) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm (Dbl a),∀ i,e (Sum.inl i) = f i := by
  classical
  let L : Fin a → Dbl a := Sum.inl
  let g := Equiv.ofInjective L Sum.inl_injective
  let q := g.symm.trans (Equiv.ofInjective f hf)
  refine ⟨q.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem q _ (show Sum.inl i ∈ Set.range L from ⟨i,rfl⟩)]
  change ((Equiv.ofInjective f hf) (g.symm (g i))).val = f i
  rw [g.symm_apply_apply]
  rfl

private theorem frame_apply (G : Dsq a) (i : Dbl a) (j : Fin a) :
    (G.map (algebraMap ℝ ℂ) * fromRows (1 : Matrix (Fin a) (Fin a) ℂ)
      (-Complex.I • (1 : Matrix (Fin a) (Fin a) ℂ)) : Matrix (Dbl a) (Fin a) ℂ) i j = G i (Sum.inl j) - G i (Sum.inr j) * Complex.I := by
  rw [← fromCols_toCols (G.map _),fromCols_mul_fromRows,Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_one]
  simp [sub_eq_add_neg,mul_comm]

/-- Every nonsingular real matrix lies in a row-permuted chart with bounded X. -/
theorem chart_cover (G : Dsq a) (hg : G.det ≠ 0) :
    ∃ (e : Equiv.Perm (Dbl a)) (H : Rows a) (X Y : Sq a),
      G.submatrix e id = sectionMat X Y * center H ∧
      (center H).det ≠ 0 ∧ Y.det ≠ 0 ∧ X ∈ chartBox a 1 := by
  let C := G.map (algebraMap ℝ ℂ) *
    fromRows (1 : Matrix (Fin a) (Fin a) ℂ) (-Complex.I • 1)
  obtain ⟨f,hf,hdet,hb⟩ := bounded_complex_frame_chart G G⁻¹
    (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg))
  obtain ⟨e,he⟩ := extend_rows f hf
  let H := G.submatrix f id
  let D := C.submatrix f id
  let R := C.submatrix (fun i : Fin a => e (Sum.inr i)) id
  let W := R * D⁻¹
  let X := W.map Complex.re
  let Y := -(W.map Complex.im)
  have hw : W * D = R := by
    rw [show W = R*D⁻¹ from rfl,Matrix.mul_assoc,nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hdet),
      Matrix.mul_one]
  have hw' (i j : Fin a) : ∑ k, W i k * (G (f k) (Sum.inl j) - G (f k) (Sum.inr j) * Complex.I) =
      G (e (Sum.inr i)) (Sum.inl j) - G (e (Sum.inr i)) (Sum.inr j) * Complex.I := by
    have hu := congrArg (fun M => M i j) hw
    change (W*D) i j = R i j at hu
    rw [Matrix.mul_apply] at hu
    simpa only [D,R,submatrix_apply,id_eq,C,frame_apply] using hu
  have heq : G.submatrix e id = sectionMat X Y * center H := by
    rw [sectionMat,center,fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.zero_mul,add_zero]
    ext i j
    rcases i with i|i
    · rcases j with j|j <;> simp [H,he]
    rcases j with j|j
    · have h := congrArg Complex.re (hw' i j)
      simp [Complex.re_sum,Complex.mul_re,Finset.sum_add_distrib] at h
      simpa [H,X,Y,Matrix.mul_apply,Finset.sum_neg_distrib] using h.symm
    · have h := congrArg Complex.im (hw' i j)
      simp [Complex.im_sum,Complex.mul_im,Finset.sum_neg_distrib,Finset.sum_add_distrib] at h
      simp [H,X,Y,Matrix.mul_apply]
      linarith
  have hz : (G.submatrix e id).det ≠ 0 := by
    rw [← abs_ne_zero,show |(G.submatrix e id).det| = |G.det| from
      abs_det_submatrix_equiv_equiv e (Equiv.refl _) G]
    exact abs_ne_zero.mpr hg
  rw [heq,det_mul,sectionMat,complex_orbit_chart_det] at hz
  refine ⟨e,H,X,Y,heq,right_ne_zero_of_mul hz,left_ne_zero_of_mul hz,fun i j => ?_⟩
  exact (Complex.abs_re_le_norm (W i j)).trans (hb (e (Sum.inr i)) j)

end
end Matrices.Prescribed
namespace Matrices.Prescribed

open MeasureTheory Matrix
open scoped ENNReal

theorem fromRows_volume (a : ℕ) {ι : Type} [Fintype ι] :
    MeasurePreserving (fun p : Matrix (Fin a) ι ℝ × Matrix (Fin a) ι ℝ =>
      fromRows p.1 p.2)
      ((matrixVolume (Fin a) ι).prod (matrixVolume (Fin a) ι))
      (matrixVolume (Fin a ⊕ Fin a) ι) :=
  volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin a => ι → ℝ)

theorem fromCols_volume (a : ℕ) {ι : Type} [Fintype ι] :
    MeasurePreserving (fun p : Matrix ι (Fin a) ℝ × Matrix ι (Fin a) ℝ =>
      fromCols p.1 p.2)
      ((matrixVolume ι (Fin a)).prod (matrixVolume ι (Fin a)))
      (matrixVolume ι (Fin a ⊕ Fin a)) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin a => ℝ)).symm
  have he : MeasurePreserving e :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin a => ℝ)
  have hh : MeasurePreserving (fun X : ι → (Fin a → ℝ) × (Fin a → ℝ) => fun i => e (X i)) :=
    volume_preserving_pi (α' := fun _ => (Fin a → ℝ) × (Fin a → ℝ))
      (β' := fun _ => Fin a ⊕ Fin a → ℝ) (fun _ => he)
  exact hh.comp (volume_measurePreserving_arrowProdEquivProdArrow
    (Fin a → ℝ) (Fin a → ℝ) ι).symm

theorem permute_rows_volume {ι κ : Type} [Fintype ι] [Fintype κ] (e : Equiv.Perm ι) :
    MeasurePreserving (fun A : Matrix ι κ ℝ => A.submatrix e id)
      (matrixVolume ι κ) (matrixVolume ι κ) := by
  have he := volume_measurePreserving_piCongrLeft (fun _ : ι => κ → ℝ) e.symm
  change MeasurePreserving (fun A : ι → κ → ℝ => fun i j => A (e i) j)
  convert he using 1
  funext A i
  obtain ⟨i,rfl⟩ := e.symm.surjective i
  simp [MeasurableEquiv.coe_piCongrLeft]

open scoped Matrix.Norms.Operator

private theorem measurable_ne {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x ≠ g x} :=
  (measurableSet_eq_fun hf hg).compl

theorem inverse_density_box (a : ℕ) {R : ℝ} :
    (∫⁻ Y in {Y : Matrix (Fin a) (Fin a) ℝ | Y.det ≠ 0},
      ENNReal.ofReal (|Y⁻¹.det|^(2*a)) *
      (chartBox a R).indicator (fun _ => 1) Y⁻¹ ∂matrixVolume (Fin a) (Fin a)) ≤
      ENNReal.ofReal (2*R)^(a*a) := by
  let μ := matrixVolume (Fin a) (Fin a)
  have hs : MeasurableSet {Y : Matrix (Fin a) (Fin a) ℝ | Y.det ≠ 0} :=
    measurable_ne continuous_id.matrix_det.measurable measurable_const
  have hb : MeasurableSet (chartBox a R) := by
    simp only [chartBox,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le (continuous_abs.measurable.comp Matrix.measurable_apply) measurable_const
  rw [← real_matrix_inverse_lintegral μ hs (fun _ h => h)
    ((chartBox a R).indicator (fun _ => 1))]
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [lintegral_indicator hb,lintegral_one]
  rw [Measure.restrict_apply_univ,chartBox_volume]

end Matrices.Prescribed
namespace Matrices.Prescribed

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section
variable {a : ℕ}

def dWeight (G : Dsq a) := ENNReal.ofReal (|G.det|⁻¹^(2*a))
def cWeight (H : Rows a) := ENNReal.ofReal (|(center H).det|⁻¹^a)

theorem weight_identity (H : Rows a) (X Y : Sq a) (hh : (center H).det ≠ 0) :
    ENNReal.ofReal (|(center H).det|^a) * dWeight (sectionMat X Y * center H) =
      ENNReal.ofReal (|Y⁻¹.det|^(2*a)) * cWeight H := by
  rw [dWeight,cWeight,det_mul,sectionMat,complex_orbit_chart_det,abs_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_inv,mul_pow,show 2*a=a+a by omega,pow_add (|(center H).det|⁻¹)]
  have he : |(center H).det|^a * |(center H).det|⁻¹^a = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ (abs_ne_zero.mpr hh),one_pow]
  calc
    _ = |Y.det|⁻¹^(a+a) * (|(center H).det|^a * |(center H).det|⁻¹^a) *
        |(center H).det|⁻¹^a := by ring
    _ = _ := by rw [he,mul_one]

def rowChart (a : ℕ) := {G : Dsq a |
  (center G.toRows₁).det ≠ 0 ∧ G.det ≠ 0 ∧
  (G.toRows₂ * (center G.toRows₁)⁻¹).toCols₁ ∈ chartBox a 1}

theorem mem_chart (H : Rows a) (X Y : Sq a) (hh : (center H).det ≠ 0) :
    sectionMat X Y * center H ∈ rowChart a ↔ Y.det ≠ 0 ∧ X ∈ chartBox a 1 := by
  have he : (sectionMat X Y * center H).det = Y.det * (center H).det := by
    rw [det_mul,sectionMat,complex_orbit_chart_det]
  rw [rowChart,Set.mem_ofPred,he,chart_rows,toRows₁_fromRows,toRows₂_fromRows,
    Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),Matrix.mul_one,
    toCols₁_fromCols]
  simp [hh]

theorem measurable_center : Measurable (center (a := a)) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j)
  · exact Matrix.measurable_apply
  · exact Matrix.measurable_apply
  · exact Matrix.measurable_apply.neg
  · exact Matrix.measurable_apply

theorem measurable_section : Measurable (fun p : Sq a × Sq a => sectionMat p.1 p.2) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j)
  · exact measurable_const
  · exact measurable_const
  · exact measurable_fst.eval_matrix
  · exact measurable_snd.eval_matrix

theorem measurable_rowChart (a : ℕ) : MeasurableSet (rowChart a) := by
  have hm : Measurable (fun G : Dsq a => center G.toRows₁) :=
    measurable_center.comp (Measurable.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)
  have hn : Measurable (fun G : Dsq a => G.toRows₂ * (center G.toRows₁)⁻¹) :=
    measurable_rect_mul (Measurable.of_eval_matrix _ fun _ _ => Matrix.measurable_apply)
      (measurable_matrix_inverse.comp hm)
  simp only [rowChart,Set.ofPred_and]
  refine (measurable_ne (continuous_id.matrix_det.measurable.comp hm)
    measurable_const).inter ((measurable_ne continuous_id.matrix_det.measurable
      measurable_const).inter ?_)
  have hb : MeasurableSet (chartBox a 1) := by
    simp only [chartBox,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le (continuous_abs.measurable.comp Matrix.measurable_apply) measurable_const
  have hc : Measurable (fun G : Dsq a => (G.toRows₂ * (center G.toRows₁)⁻¹).toCols₁) :=
    Measurable.of_eval_matrix _ fun _ _ => hn.eval_matrix
  exact hb.preimage hc

end
end Matrices.Prescribed
namespace Matrices.Prescribed

open Matrix

noncomputable section
variable {a : ℕ}

def complexJ (a : ℕ) : Dsq a := fromBlocks 0 (-1) 1 0

def phys (α β : ℝ) (G : Dsq a) := frob (α • (1 : Dsq a) + β • (G * complexJ a * G⁻¹))

theorem physical_bound {H : Rows a} {X Y : Sq a} (hh : (center H).det ≠ 0) (hy : Y.det ≠ 0)
    {α β T : ℝ} (hb : β ≠ 0) (hp : phys α β (sectionMat X Y * center H) ≤ T) :
    Y⁻¹ ∈ chartBox a (T / |β|) := by
  have hc : center H * complexJ a = complexJ a * center H := by
    simpa [center,complexJ] using complex_centralizer_blocks H.toCols₁ (-H.toCols₂)
  let Z := Y⁻¹
  let R := fromBlocks (1 : Sq a) 0 (-Z*X) Z
  obtain ⟨hl,_,he⟩ := complex_orbit_chart X Y Z (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy))
    (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy))
  have hi : (sectionMat X Y * center H)⁻¹ = (center H)⁻¹ * R := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (center H),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),Matrix.one_mul]
    exact hl
  unfold phys at hp
  rw [hi,Matrix.mul_assoc (sectionMat X Y) (center H),hc,Matrix.mul_assoc,Matrix.mul_assoc (complexJ a),
    ← Matrix.mul_assoc (center H),mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),Matrix.one_mul,
    ← Matrix.mul_assoc,show sectionMat X Y * complexJ a * R = _ from he] at hp
  exact complex_orbit_inverse_bound X Y Z hb hp

theorem phys_permute (α β : ℝ) {G : Dsq a} (hg : G.det ≠ 0) (e : Equiv.Perm (Dbl a)) :
    phys α β (G.submatrix e id) = phys α β G := by
  have hi : (G.submatrix e id)⁻¹ = G⁻¹.submatrix id e := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)]
    simp
  unfold phys
  have he : G.submatrix e id * complexJ a = (G * complexJ a).submatrix e id :=
    (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm
  rw [hi,he,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  unfold frob
  congr 1
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp [Matrix.one_apply]

end
end Matrices.Prescribed


namespace Matrices.Prescribed
open MeasureTheory Matrix
open scoped ENNReal

noncomputable section
variable {a : ℕ}

local instance sfMatrix (ι κ : Type) [Fintype ι] [Fintype κ] : SFinite (matrixVolume ι κ) := by
  change SFinite (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => (volume : Measure ℝ))))
  infer_instance

abbrev sqVol (a : ℕ) := matrixVolume (Fin a) (Fin a)
abbrev rowsVol (a : ℕ) := matrixVolume (Fin a) (Dbl a)
abbrev dblVol (a : ℕ) := matrixVolume (Dbl a) (Dbl a)

def sliceWeight (R : ℝ) (p : Sq a × Sq a) : ℝ≥0∞ :=
  (chartBox a 1).indicator (fun _ => 1) p.1 *
    {Y : Sq a | Y.det ≠ 0}.indicator
      (fun Y => ENNReal.ofReal (|Y⁻¹.det|^(2*a)) *
        (chartBox a R).indicator (fun _ => 1) Y⁻¹) p.2

theorem meas_chartBox (R : ℝ) : MeasurableSet (chartBox a R) := by
  simp only [chartBox,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le (continuous_abs.measurable.comp Matrix.measurable_apply) measurable_const

theorem meas_det (ι : Type) [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℝ => A.det) := continuous_id.matrix_det.measurable

theorem meas_sliceWeight (R : ℝ) : Measurable (sliceWeight (a := a) R) := by
  refine ((measurable_const.indicator (meas_chartBox 1)).comp measurable_fst).mul ?_
  refine Measurable.comp (Measurable.indicator ?_ (measurable_ne (meas_det _)
    measurable_const)) measurable_snd
  exact ((((meas_det _).comp measurable_matrix_inverse).norm.pow_const _).ennreal_ofReal).mul
    ((measurable_const.indicator (meas_chartBox R)).comp measurable_matrix_inverse)

theorem sliceWeight_integral (a : ℕ) (R : ℝ) :
    (∫⁻ p, sliceWeight R p ∂(sqVol a).prod (sqVol a)) ≤
      ENNReal.ofReal 2^(a*a) * ENNReal.ofReal (2*R)^(a*a) := by
  rw [lintegral_prod _ (meas_sliceWeight R).aemeasurable]
  unfold sliceWeight
  have hn (X : Sq a) : (chartBox a 1).indicator (fun _ => (1:ℝ≥0∞)) X ≠ ⊤ := by
    by_cases hx : X ∈ chartBox a 1 <;> simp [hx]
  simp_rw [lintegral_const_mul' _ _ (hn _)]
  rw [lintegral_mul_const _ (measurable_const.indicator (meas_chartBox 1)),
    lintegral_indicator (meas_chartBox 1),lintegral_one,Measure.restrict_apply_univ,chartBox_volume,
    mul_one,lintegral_indicator (measurable_ne (meas_det _) measurable_const)]
  exact mul_le_mul_right (inverse_density_box a) _

def chartTerm (F : Dsq a → ℝ≥0∞) := (rowChart a).indicator (fun G => dWeight G * F G)

theorem meas_chartTerm {F : Dsq a → ℝ≥0∞} (hf : Measurable F) :
    Measurable (chartTerm F) :=
  (((((continuous_abs.measurable.comp (meas_det _)).inv).pow_const _).ennreal_ofReal).mul hf).indicator (measurable_rowChart a)

theorem split_chart {F : Dsq a → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ G,chartTerm F G ∂dblVol a) ≤
      ∫⁻ H,∫⁻ p : Sq a × Sq a, ENNReal.ofReal (|(center H).det|^a) *
        chartTerm F (sectionMat p.1 p.2 * center H) ∂(sqVol a).prod (sqVol a) ∂rowsVol a := by
  have hm := meas_chartTerm hf
  have hp := fromRows_volume a (ι := Dbl a)
  rw [← hp.lintegral_comp hm,lintegral_prod (fun p : Rows a × Rows a => chartTerm F (fromRows p.1 p.2)) (hm.comp hp.measurable).aemeasurable]
  refine lintegral_mono fun H => ?_
  by_cases hh : (center H).det = 0
  · have hz (D : Rows a) : chartTerm F (fromRows H D) = 0 := by
      exact Set.indicator_of_notMem (fun h => h.1 hh) _
    simp [hz]
  let g (D : Rows a) := chartTerm F (fromRows H D)
  have hg : Measurable g := hm.comp (hp.measurable.comp measurable_prodMk_left)
  have hu := bottom_rows_lintegral a hh g hg
  have hr := fromCols_volume a (ι := Fin a)
  have hx : Measurable (fun D : Rows a => g (D * center H)) :=
    hg.comp (measurable_rect_mul measurable_id measurable_const)
  rw [← hr.lintegral_comp hx] at hu
  have hn := (ENNReal.ofReal_pos.mpr (pow_pos (abs_pos.mpr hh) a)).ne'
  have hi := ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr hh) a)] at hu
  simp only [chart_rows]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change (∫⁻ D,g D ∂rowsVol a) ≤
    ENNReal.ofReal (|(center H).det|^a) * ∫⁻ p : Sq a × Sq a,
      g (fromCols p.1 p.2 * center H) ∂(sqVol a).prod (sqVol a)
  rw [hu,← mul_assoc,hi,one_mul]
theorem one_chart_bound {F : Dsq a → ℝ≥0∞} (hf : Measurable F)
    {α β T : ℝ} (hb : β ≠ 0)
    (ht : ∀ G, F G ≠ 0 → G.det ≠ 0 → phys α β G ≤ T)
    {C : ℝ≥0∞} (hc : ∀ X Y : Sq a, Y.det ≠ 0 →
      (∫⁻ H, cWeight H * F (sectionMat X Y * center H) ∂rowsVol a) ≤ C) :
    (∫⁻ G,chartTerm F G ∂dblVol a) ≤
      ENNReal.ofReal 2^(a*a) * ENNReal.ofReal (2*(T/|β|))^(a*a) * C := by
  let R := T/|β|
  let g (H : Rows a) (p : Sq a × Sq a) :=
    sliceWeight R p * (cWeight H * F (sectionMat p.1 p.2 * center H))
  have hg : Measurable (Function.uncurry g) :=
    ((meas_sliceWeight R).comp measurable_snd).mul
      ((((((meas_det _).comp (measurable_center.comp measurable_fst)).norm.inv).pow_const _).ennreal_ofReal).mul
        (hf.comp (measurable_rect_mul (measurable_section.comp measurable_snd)
          (measurable_center.comp measurable_fst))))
  refine (split_chart hf).trans (le_trans (b := ∫⁻ H,∫⁻ p,g H p
    ∂(sqVol a).prod (sqVol a) ∂rowsVol a) ?_ ?_)
  · refine lintegral_mono fun H => lintegral_mono fun p => ?_
    by_cases hm : sectionMat p.1 p.2 * center H ∈ rowChart a
    · have hh := hm.1
      rw [chart_rows,toRows₁_fromRows] at hh
      obtain ⟨hy,hx⟩ := (mem_chart H p.1 p.2 hh).mp hm
      rw [chartTerm,Set.indicator_of_mem hm,← mul_assoc,weight_identity _ _ _ hh]
      by_cases hz : F (sectionMat p.1 p.2 * center H) = 0
      · simp [hz]
      have hY := physical_bound hh hy hb (ht _ hz hm.2.1)
      change p.2⁻¹ ∈ chartBox a R at hY
      simp [g,sliceWeight,hx,hy,hY,mul_assoc]
    simp [chartTerm,hm]
  rw [lintegral_lintegral_swap (f := g) hg.aemeasurable]
  refine le_trans (b := ∫⁻ p, sliceWeight R p * C ∂(sqVol a).prod (sqVol a)) ?_ ?_
  · refine lintegral_mono fun p => ?_
    by_cases hy : p.2.det = 0
    · simp [g,sliceWeight,hy]
    unfold g
    have hm : Measurable (fun H => cWeight H * F (sectionMat p.1 p.2 * center H)) :=
      (((((meas_det _).comp measurable_center).norm.inv).pow_const _).ennreal_ofReal).mul
        (hf.comp (measurable_rect_mul measurable_const measurable_center))
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul_right (hc _ _ hy) _
  rw [lintegral_mul_const _ (meas_sliceWeight R)]
  exact mul_le_mul_left (sliceWeight_integral a R) _

/-- Complex-pair orbital bound in a form that can be used without choosing
a global measurable section. The hypothesis on C is the mass of the test
along each centralizer fibre, in the top-row coordinates of the real form. -/
theorem complex_fibre_bound {F : Dsq a → ℝ≥0∞} (hf : Measurable F)
    {α β T : ℝ} (hb : β ≠ 0)
    (ht : ∀ G, F G ≠ 0 → G.det ≠ 0 ∧ phys α β G ≤ T)
    {C : ℝ≥0∞} (hc : ∀ (e : Equiv.Perm (Dbl a)) (X Y : Sq a), Y.det ≠ 0 →
      (∫⁻ H, cWeight H * F ((sectionMat X Y * center H).submatrix e id) ∂rowsVol a) ≤ C) :
    (∫⁻ G,dWeight G * F G ∂dblVol a) ≤
      ((2*a).factorial : ℝ≥0∞) *
        (ENNReal.ofReal 2^(a*a) * ENNReal.ofReal (2*(T/|β|))^(a*a) * C) := by
  let G (e : Equiv.Perm (Dbl a)) (A : Dsq a) := F (A.submatrix e.symm id)
  have hg (e) : Measurable (G e) := hf.comp (permute_rows_volume e.symm).measurable
  let S (e : Equiv.Perm (Dbl a)) (A : Dsq a) := chartTerm (G e) (A.submatrix e id)
  have hs (e) : Measurable (S e) :=
    (meas_chartTerm (hg e)).comp (permute_rows_volume e).measurable
  have he (A : Dsq a) : dWeight A * F A ≤ ∑ e, S e A := by
    by_cases hz : F A = 0
    · simp [hz]
    obtain ⟨e,H,X,Y,h,hh,hy,hx⟩ := chart_cover A (ht A hz).1
    refine le_trans ?_ (Finset.single_le_sum (f := fun e => S e A) (fun _ _ => zero_le)
      (Finset.mem_univ e))
    have hm : A.submatrix e id ∈ rowChart a := h.symm ▸ (mem_chart H X Y hh).mpr ⟨hy,hx⟩
    unfold S
    rw [chartTerm,Set.indicator_of_mem hm,dWeight,dWeight,
      show |(A.submatrix e id).det| = |A.det| from abs_det_submatrix_equiv_equiv e (Equiv.refl _) A]
    simp [G,Matrix.submatrix_submatrix]
  refine (lintegral_mono he).trans ?_
  rw [lintegral_finsetSum _ (fun e _ => hs e)]
  have ha (e) : (∫⁻ A,S e A ∂dblVol a) ≤
      ENNReal.ofReal 2^(a*a) * ENNReal.ofReal (2*(T/|β|))^(a*a) * C := by
    have hu := (permute_rows_volume (κ := Dbl a) e).lintegral_comp (meas_chartTerm (hg e))
    refine le_trans hu.le (one_chart_bound (α := α) (hg e) hb ?_ (hc e.symm))
    intro A hn hA
    rw [← phys_permute α β hA e.symm]
    exact (ht _ hn).2
  refine (Finset.sum_le_sum (fun e _ => ha e)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_perm,
    show Fintype.card (Dbl a) = 2*a by simp [Dbl,two_mul]]
end
end Matrices.Prescribed
