module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace SoficEntropy

open Classical MeasureTheory Filter
open scoped ENNReal

variable {C Ω : Type} [MeasurableSpace C] [MeasurableSpace Ω]

/-- The diagonal contribution records the proposed colours on marked
sites. The second term accounts for the uniform permutation of the rest. -/
def endpoints (ν η : Measure C) (a : ℝ≥0∞) : Measure (C × C) :=
  η.map (fun x => (x,x)) + a • (ν-η).prod (ν-η)

lemma diagonal_mass [MeasurableEq C] (ν η : Measure C) [IsFiniteMeasure ν]
    [NullSingletonClass ν] (a : ℝ≥0∞) {E : Set C} (h : MeasurableSet E) :
    endpoints ν η a (Set.diagonal C ∩ Prod.fst ⁻¹' E) = η E := by
  let A := Set.diagonal C ∩ Prod.fst ⁻¹' E
  have hm : MeasurableSet A := measurableSet_diagonal.inter (measurable_fst h)
  have he : (ν-η).prod (ν-η) A = 0 := by
    have hu : ν - η ≤ ν := Measure.sub_le
    let _ : IsFiniteMeasure (ν-η) := isFiniteMeasure_of_le _ hu
    rw [Measure.prod_apply hm]
    have hn (x : C) : (ν - η) (Prod.mk x ⁻¹' A) = 0 := by
      refine measure_mono_null (t := {x}) ?_ (measure_mono_null (Set.Subset.rfl) ?_)
      · exact fun y hy => (show x=y from hy.1).symm
      · exact le_zero_iff.mp ((hu _).trans (measure_singleton x).le)
    simp [hn]
  have pre : (fun x : C => (x,x)) ⁻¹' A = E := by
    ext x; simp [A,Set.diagonal]
  change endpoints ν η a A = _
  rw [endpoints,Measure.add_apply,Measure.smul_apply,he,smul_zero,add_zero,
    Measure.map_apply (f:=fun x : C => (x,x)) (measurable_id.prodMk measurable_id) hm,pre]

def markedLaw (μ : Measure Ω) (p : C → ℝ) (X Y : Ω → C) : Measure C :=
  (μ.withDensity (fun x => ENNReal.ofReal (p (X x)))).map Y

lemma cross (μ : Measure Ω) (p : C → ℝ) (hp : Measurable p) (h0 : ∀ c, 0 ≤ p c)
    {X Y : Ω → C} (hx : Measurable X) (hy : Measurable Y) :
    ∫ c, p c ∂markedLaw μ p X Y = ∫ x, p (X x) * p (Y x) ∂μ := by
  rw [markedLaw,integral_map hy.aemeasurable hp.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f:=fun x => ENNReal.ofReal (p (X x))) (hp.comp hx).ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (h0 _)]

end SoficEntropy
