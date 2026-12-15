module

public import Matrices.PrescribedRatInfinity
public import Matrices.PrescribedFinitePivot

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory IsDedekindDomain
open scoped ENNReal
noncomputable section

abbrev RatA := AdeleRing (𝓞 ℚ) ℚ

def ratSplit : RatA ≃+* ℝ × FinRing ℚ :=
  ratInfinity.prodCongr (RingEquiv.refl _)

theorem ratSplit_apply (x : RatA) : ratSplit x = (ratInfinity x.1,x.2) := rfl
theorem ratSplit_principal (x : ℚ) :
    ratSplit (algebraMap ℚ RatA x) = ((x : ℝ),algebraMap ℚ (FinRing ℚ) x) :=
  Prod.ext (ratInfinity_principal x) rfl

theorem ratSplit_preserving : MeasurePreserving ratSplit (additiveAdeleHaar (𝓞 ℚ) ℚ)
    (volume.prod (additiveFiniteHaar (𝓞 ℚ) ℚ)) := by
  rw [additiveAdeleHaar,rat_adelicSqrtDiscr,inv_one,one_smul]
  exact ratInfinity_preserving.prod (MeasurePreserving.id _)

theorem ratSplit_symm_preserving : MeasurePreserving ratSplit.symm
    (volume.prod (additiveFiniteHaar (𝓞 ℚ) ℚ)) (additiveAdeleHaar (𝓞 ℚ) ℚ) := by
  have hm : Measurable ratSplit.symm :=
    ratInfinity_symm_continuous.measurable.prodMap measurable_id
  refine ⟨hm,?_⟩
  rw [← ratSplit_preserving.map_eq,Measure.map_map hm ratSplit_preserving.measurable]
  rw [show (ratSplit.symm ∘ ratSplit) = (id : RatA → RatA) from funext ratSplit.symm_apply_apply,
    Measure.map_id]

end
end Matrices.Prescribed
