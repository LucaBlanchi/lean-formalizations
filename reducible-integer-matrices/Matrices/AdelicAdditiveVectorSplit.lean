module

public import Matrices.AdelicAdditiveVector
public import Matrices.AdelicAdditiveTranspose

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

abbrev additiveArchVector (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  Measure.pi (fun _ : Fin n => additiveArchHaar K)

abbrev additiveFiniteVector (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  Measure.pi (fun _ : Fin n => additiveFiniteHaar (𝓞 K) K)

theorem additive_vector_split {s : Set (Fin n → FiniteAdeleRing (𝓞 K) K)} (hs : MeasurableSet s)
    {f : (Fin n → InfiniteAdeleRing K) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, (if (fun i => (x i).2) ∈ s then f (fun i => (x i).1) else 0) ∂adelicVectorHaar K n) =
      (adelicSqrtDiscr K)⁻¹ ^ n * ((∫⁻ x, f x ∂additiveArchVector K n) * additiveFiniteVector K n s) := by
  let μ := (additiveArchHaar K).prod (additiveFiniteHaar (𝓞 K) K)
  have hc : SigmaFinite ((adelicSqrtDiscr K)⁻¹ • μ) :=
    inferInstanceAs (SigmaFinite (additiveAdeleHaar (𝓞 K) K))
  let p := measurePreserving_arrowProdEquivProdArrow _ _ (Fin n)
    (fun _ => additiveArchHaar K) (fun _ => additiveFiniteHaar (𝓞 K) K)
  change (∫⁻ x : AdelicVector K n, _ ∂Measure.pi (fun _ => (adelicSqrtDiscr K)⁻¹ • μ)) = _
  erw [additive_pi_scale,lintegral_smul_measure,Fintype.card_fin,smul_eq_mul]
  congr 1
  let g := s.indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  have he := p.lintegral_comp ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  simp only [Pi.mul_apply,Function.comp_apply] at he
  rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable,show (∫⁻ y, g y ∂additiveFiniteVector K n) =
    additiveFiniteVector K n s from lintegral_indicator_one hs] at he
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro x
  simp [g,Set.indicator,mul_ite]
  rfl

end
end Matrices
