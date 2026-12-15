module

public import Matrices.ExactGroupDomain
public import Matrices.AdelicAdditiveModulus
public import Matrices.CosetUnfolding

@[expose] public section

namespace Matrices
open Set MeasureTheory NumberField
open scoped ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

def adelicPrincipalDomain : Set (AdelicGL K n) :=
  Classical.choose (principalGL_exact_domain (𝓞 K) K n)

 theorem adelicPrincipalDomain_measurable : MeasurableSet (adelicPrincipalDomain K n) :=
  (Classical.choose_spec (principalGL_exact_domain (𝓞 K) K n)).1

 theorem adelicPrincipalDomain_exact (x : AdelicGL K n) :
    ∃! g : principalGL (𝓞 K) K n, g • x ∈ adelicPrincipalDomain K n :=
  (Classical.choose_spec (principalGL_exact_domain (𝓞 K) K n)).2 x

 theorem adelicPrincipalDomain_fundamental (μ : Measure (AdelicGL K n)) :
    IsFundamentalDomain (principalGL (𝓞 K) K n) (adelicPrincipalDomain K n) μ :=
  IsFundamentalDomain.mk' (adelicPrincipalDomain_measurable K n).nullMeasurableSet
    (adelicPrincipalDomain_exact K n)

def principalModuleIntegral (μ : Measure (AdelicGL K n)) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ g in adelicPrincipalDomain K n, f (adelicAdditiveModule g) ∂μ

def centralizerBandVolume (μ : Measure (AdelicGL K n)) (a b : ℝ) : ℝ≥0∞ :=
  principalModuleIntegral K n μ ((Ico a b).indicator (fun _ => 1))

 theorem principalModuleIntegral_eq (μ : Measure (AdelicGL K n)) [μ.IsMulLeftInvariant]
    (f : ℝ → ℝ≥0∞) {D : Set (AdelicGL K n)}
    (hD : IsFundamentalDomain (principalGL (𝓞 K) K n) D μ) :
    principalModuleIntegral K n μ f = ∫⁻ g in D, f (adelicAdditiveModule g) ∂μ := by
  apply (adelicPrincipalDomain_fundamental K n μ).setLIntegral_eq hD
  intro h x
  change f (adelicAdditiveModule (h.val*x)) = f (adelicAdditiveModule x)
  rw [map_mul,adelicAdditiveModule_principal,one_mul]

 theorem centralizerBandVolume_eq (μ : Measure (AdelicGL K n)) [μ.IsMulLeftInvariant]
    {D : Set (AdelicGL K n)} (hD : IsFundamentalDomain (principalGL (𝓞 K) K n) D μ)
    (a b : ℝ) : centralizerBandVolume K n μ a b =
      μ (D ∩ {g : AdelicGL K n | a ≤ adelicAdditiveModule g ∧ adelicAdditiveModule g < b}) := by
  rw [centralizerBandVolume,principalModuleIntegral_eq K n μ _ hD]
  have he : (fun g : AdelicGL K n => (Ico a b).indicator (fun _ => (1:ℝ≥0∞))
      (adelicAdditiveModule g)) =
      {g : AdelicGL K n | a ≤ adelicAdditiveModule g ∧ adelicAdditiveModule g < b}.indicator
        (fun _ => 1) := by
    funext g
    rfl
  rw [he,lintegral_indicator (adelicAdditiveModule_band a b),lintegral_one,Measure.restrict_apply_univ,
    Measure.restrict_apply (adelicAdditiveModule_band a b),inter_comm]

end
end Matrices
