module

public import Matrices.PrescribedComplexHaar
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Operator
noncomputable section

theorem gl_haar_of_weight {X Y : Type*} [Group X] [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y] [BorelSpace Y]
    {j : X → Y} (hj : MeasurableEmbedding j) (hopen : IsOpenMap j) (hjc : Continuous j)
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (w : Y → ℝ) (hw : Measurable w) (hc : Continuous (w ∘ j)) (hp : ∀ x, 0 < w (j x))
    (c : ℝ≥0∞) (h0 : c ≠ 0) (ht : c ≠ ⊤)
    (ν : Measure X) (he : ν = (c • μ.withDensity (fun y => ENNReal.ofReal (w y))).comap j)
    (hinv : ∀ P Q,MeasurePreserving (fun x => P*x*Q) ν ν) :
    ν.IsHaarMeasure where
  map_mul_left_eq_self g := by simpa using (hinv g 1).map_eq
  open_pos U ho hu := by
    have hu' := hopen U ho
    have hsub : j '' U ⊆ {y | ENNReal.ofReal (w y) ≠ 0} := by
      rintro _ ⟨x,_,rfl⟩
      exact (ENNReal.ofReal_pos.mpr (hp x)).ne'
    rw [he,hj.comap_apply,Measure.smul_apply,smul_eq_mul]
    apply mul_ne_zero h0
    rw [Ne,withDensity_apply_eq_zero hw.ennreal_ofReal,Set.inter_eq_self_of_subset_right hsub]
    exact hu'.measure_ne_zero μ (hu.image _)
  lt_top_of_isCompact K hk := by
    have hK := hk.image hjc
    obtain ⟨C,hC⟩ := (hk.image hc).bddAbove
    rw [he,hj.comap_apply,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hK.measurableSet]
    apply ENNReal.mul_lt_top ht.lt_top
    calc
      _ ≤ ∫⁻ _ in j '' K, ENNReal.ofReal C ∂μ := by
        apply setLIntegral_mono' hK.measurableSet
        rintro _ ⟨x,hx,rfl⟩
        exact ENNReal.ofReal_le_ofReal (hC ⟨x,hx,rfl⟩)
      _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance realGL_isHaar : (realGLHaar ι).IsHaarMeasure := by
  refine gl_haar_of_weight real_val_embedding Units.isOpenMap_val Units.continuous_val
    (matrixVolume ι ι) (fun A => |A.det|⁻¹^Fintype.card ι)
    (continuous_id.matrix_det.abs.measurable.inv.pow_const _) ?_ ?_ 1 one_ne_zero
    ENNReal.one_ne_top _ (by rw [one_smul];rfl) realGL_preserving
  · exact (Units.continuous_val.matrix_det.abs.inv₀
      (fun P => abs_ne_zero.mpr (isUnit_iff_ne_zero.mp
        (P.val.isUnit_iff_isUnit_det.mp P.isUnit)))).pow _
  intro P
  have hn := isUnit_iff_ne_zero.mp (P.val.isUnit_iff_isUnit_det.mp P.isUnit)
  positivity

instance realGL_right : (realGLHaar ι).IsMulRightInvariant where
  map_mul_right_eq_self g := by simpa using (realGL_preserving 1 g).map_eq

instance complexVol_isAddHaar (a : ℕ) : (complexVol a).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure (α := fun _ : Fin a => Fin a → ℂ) (fun _ => volume)

local instance (a : ℕ) : BorelSpace (Matrix (Fin a) (Fin a) ℂ) := inferInstanceAs (BorelSpace (Fin a → Fin a → ℂ))

instance complexGL_isHaar (a : ℕ) : (complexGLHaar a).IsHaarMeasure := by
  refine @gl_haar_of_weight (GL (Fin a) ℂ) (Csq a) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (inferInstanceAs (BorelSpace (Fin a → Fin a → ℂ))) _ complex_val_embedding Units.isOpenMap_val Units.continuous_val
    (complexVol a) inferInstance inferInstance (fun A => ‖A.det‖⁻¹^(2*a))
    (continuous_id.matrix_det.measurable.norm.inv.pow_const _) ?_ ?_ (2^(a*a))
    (by positivity) (ENNReal.pow_ne_top (by simp)) _ rfl complexGL_preserving
  · exact (Units.continuous_val.matrix_det.norm.inv₀
      (fun P => norm_ne_zero_iff.mpr (isUnit_iff_ne_zero.mp
        (P.val.isUnit_iff_isUnit_det.mp P.isUnit)))).pow _
  intro P
  have hn := isUnit_iff_ne_zero.mp (P.val.isUnit_iff_isUnit_det.mp P.isUnit)
  positivity

instance complexGL_right (a : ℕ) : (complexGLHaar a).IsMulRightInvariant where
  map_mul_right_eq_self g := by simpa using (complexGL_preserving 1 g).map_eq

end
end Matrices.Prescribed
