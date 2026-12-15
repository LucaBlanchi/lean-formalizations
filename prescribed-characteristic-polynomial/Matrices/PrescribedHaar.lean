module

public import Matrices.MatrixKernel
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Matrices.TransportVolume
public import Matrices.MatrixMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace Matrices.Prescribed

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

/-- If the weight transforms with the inverse Jacobian, its measure is invariant. -/
theorem weighted_preserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} (hf : Measurable f) {w : α → ℝ≥0∞} (hw : Measurable w)
    {c : ℝ≥0∞} (hc : c ≠ 0) (ht : c ≠ ⊤)
    (hm : μ.map f = c • μ) (he : ∀ x,w (f x) = c * w x) :
    MeasurePreserving f (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨hf,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs]
  apply (ENNReal.mul_right_inj hc ht).mp
  have hh := lintegral_map (μ := μ) (hw.indicator hs) hf
  rw [hm,lintegral_smul_measure,smul_eq_mul,lintegral_indicator hs] at hh
  rw [hh,← lintegral_const_mul c hw,← lintegral_indicator (hf hs)]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s <;> simp [hx,he]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem transport_map {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    (hp : P.det ≠ 0) (hq : Q.det ≠ 0) :
    (matrixVolume ι κ).map (fun X => P * X * Q) =
      ENNReal.ofReal ((|P.det|^Fintype.card κ * |Q.det|^Fintype.card ι)⁻¹) •
        matrixVolume ι κ := by
  have hm : Measurable (fun X : Matrix ι κ ℝ => P * X * Q) :=
    measurable_rect_mul (measurable_rect_mul measurable_const measurable_id) measurable_const
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs,Measure.smul_apply,smul_eq_mul]
  exact matrix_transport_preimage (matrixVolume ι κ) hp hq s

def realWeight (A : Matrix ι ι ℝ) := ENNReal.ofReal (|A.det|⁻¹^Fintype.card ι)

def realHaar (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  (matrixVolume ι ι).withDensity realWeight

theorem measurable_realWeight : Measurable (realWeight (ι := ι)) :=
  ((continuous_abs.measurable.comp continuous_id.matrix_det.measurable).inv.pow_const _).ennreal_ofReal

theorem realHaar_transport {P Q : Matrix ι ι ℝ} (hp : P.det ≠ 0) (hq : Q.det ≠ 0) :
    MeasurePreserving (fun X => P * X * Q) (realHaar ι) (realHaar ι) := by
  refine weighted_preserving
    (measurable_rect_mul (measurable_rect_mul measurable_const measurable_id) measurable_const)
    measurable_realWeight ?_ ENNReal.ofReal_ne_top (transport_map hp hq) ?_
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  intro X
  rw [realWeight,realWeight,det_mul,det_mul,abs_mul,abs_mul,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [mul_inv,mul_pow,inv_pow,id_eq]
  ring

end
end Matrices.Prescribed
namespace Matrices.Prescribed
open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

theorem preserving_comap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {j : X → Y} (hj : MeasurableEmbedding j) {μ : Measure Y}
    {f : X → X} {g : Y → Y} (hg : MeasurePreserving g μ μ)
    (hi : Function.Injective g) (hfs : Function.Surjective f) (he : ∀ x,j (f x) = g (j x)) :
    MeasurePreserving f (μ.comap j) (μ.comap j) := by
  have hf : Measurable f := hj.measurable_comp_iff.mp
    (by rw [show j ∘ f = g ∘ j from funext he];exact hg.measurable.comp hj.measurable)
  refine ⟨hf,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hf hs,hj.comap_apply,hj.comap_apply]
  apply le_antisymm
  · have hh : j '' (f ⁻¹' s) ⊆ g ⁻¹' (j '' s) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨f x,hx,he x⟩
    exact (measure_mono hh).trans_eq (hg.measure_preimage (hj.measurableSet_image' hs).nullMeasurableSet)
  · have hh : g ⁻¹' (j '' s) ⊆ j '' (f ⁻¹' s) := by
      rintro y ⟨x,hx,hy⟩
      obtain ⟨z,rfl⟩ := hfs x
      exact ⟨z,hx,hi ((he z).symm.trans hy)⟩
    exact (hg.measure_preimage (hj.measurableSet_image' hs).nullMeasurableSet).symm.le.trans
      (measure_mono hh)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem real_val_embedding : MeasurableEmbedding (Units.val : GL ι ℝ → Matrix ι ι ℝ) := by
  have hr : Set.range (Units.val : GL ι ℝ → Matrix ι ι ℝ) =
      {M : Matrix ι ι ℝ | M.det ≠ 0} := by
    ext M
    change IsUnit M ↔ M.det ≠ 0
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have hs : MeasurableSet (Set.range (Units.val : GL ι ℝ → Matrix ι ι ℝ)) := by
    rw [hr]
    exact (measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const).compl
  refine ⟨Units.val_injective,measurable_iff_comap_le.mpr le_rfl,?_⟩
  rintro s ⟨t,ht,rfl⟩
  rw [Set.image_preimage_eq_inter_range]
  exact ht.inter hs

def realGLHaar (ι : Type*) [Fintype ι] [DecidableEq ι] : Measure (GL ι ℝ) :=
  (realHaar ι).comap Units.val

theorem realGL_preserving (P Q : GL ι ℝ) :
    MeasurePreserving (fun A => P*A*Q) (realGLHaar ι) (realGLHaar ι) := by
  have hm := realHaar_transport (isUnit_iff_ne_zero.mp
      (P.val.isUnit_iff_isUnit_det.mp P.isUnit)) (isUnit_iff_ne_zero.mp
      (Q.val.isUnit_iff_isUnit_det.mp Q.isUnit))
  refine preserving_comap real_val_embedding hm ?_ ?_ (fun _ => rfl)
  · intro X Y h
    exact P.isUnit.mul_left_cancel (Q.isUnit.mul_right_cancel h)
  · intro A
    exact ⟨P⁻¹*A*Q⁻¹,by simp [mul_assoc]⟩

end
end Matrices.Prescribed
