module
public import Proofs.Raj.Residual

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {K : Set Torus} {L : AddSubgroup Torus} {q r n : ℕ}
    {u : Word → Lp ℂ 2 (chaos ρ q)}

lemma expectation [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K)
    (hi : IndependentMod L (fun x : K => x.val)) (hq : 0 < q)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (chaos ρ q))
    (hU : U (ContinuousMap.toLp 2 μ ℂ 1) =ᵐ[chaos ρ q] atom)
    (f : Lp ℂ 2 μ) : U f 0 = ∫ x, f x ∂μ := by
  let c : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ 1
  have H : inner ℂ c f = ∫ x, f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (1 : C(Shift,ℂ))] with x hx
    change inner ℂ ((ContinuousMap.toLp 2 μ ℂ 1) x) _ = _
    rw [hx]; simp [RCLike.inner_apply]
  rw [← H,← U.inner_map_map,L2.inner_def]
  have eq : (fun x => inner ℂ (U c x) (U f x)) =ᵐ[chaos ρ q] ({0} : Set Torus).indicator (U f) := by
    filter_upwards [hU] with x hx
    unfold c
    rw [hx]
    by_cases h : x = 0 <;> simp [RCLike.inner_apply,atom,h]
  rw [integral_congr_ae eq,integral_indicator (measurableSet_singleton _),integral_singleton]
  simp [Measure.real,mass_zero hK hi hq]

lemma mixing_limit [NullSingletonClass ρ] (hK : ∀ᵐ x ∂ρ, x ∈ K)
    (hi : IndependentMod L (fun x : K => x.val)) (hq : 0 < q)
    (hd : Fades ρ) (f g : Lp ℂ 2 (chaos ρ q)) :
    Tendsto (fun n => inner ℂ f (multiplier n _ g)) cofinite (𝓝 (g 0 * conj (f 0))) := by
  let w (x : Torus) := inner ℂ (f x) (g x)
  have hw : Integrable w (chaos ρ q) := L2.integrable_inner _ _
  have H := (weighted_decay (fades_residual hK hi hq hd) (f:=w) hw.restrict).const_add (g 0 * conj (f 0))
  rw [add_zero] at H
  apply H.congr
  intro n
  have eq : inner ℂ f (multiplier n _ g) = weighted (chaos ρ q) w n := by
    rw [L2.inner_def,weighted]
    apply integral_congr_ae
    filter_upwards [mul_ae n g] with x hx
    change inner ℂ (f x) (mult n g x) = _
    rw [hx,show fourier n x * g x = fourier n x • g x from rfl,inner_smul_right,mul_comm]
  rw [eq,weighted,weighted,← integral_add_compl (measurableSet_singleton 0) (weighted_int hw n),
    integral_singleton]
  simp [w,RCLike.inner_apply,Measure.real,mass_zero hK hi hq,residual]

end SpectralMultiplicity.Raj
