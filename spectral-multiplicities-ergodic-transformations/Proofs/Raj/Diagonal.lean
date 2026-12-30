module
public import Proofs.Raj.Multiplier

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

lemma wave_eff (h : Law ρ μ) (n : ℤ) (a : Word) :
    Lp.compMeasurePreservingₗᵢ ℂ _ (invariant h n) (wave ρ μ a) = wave ρ μ (moved n a) := by
  rw [wave,wave,map_smul,moved_norm]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μ ℂ a.value)
    (invariant h n), (invariant h n).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ a.value),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (moved n a).value] with x hx hx' hy
  exact hx.trans (hx'.trans ((moved_value _ _ _).symm.trans hy.symm))

lemma extend_eq {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f g : E →ₗᵢ[ℂ] F)
    {v : ι → E} (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (h : ∀ i, f (v i) = g (v i)) (x : E) : f x = g x := by
  have H : x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure := by rw [hv]; trivial
  apply closure_minimal _ (isClosed_eq f.continuous g.continuous) H
  intro z hz
  change f z = g z
  exact LinearMap.eqOn_span (f:=f.toLinearMap) (g:=g.toLinearMap)
    (by rintro _ ⟨i,rfl⟩; exact h i) hz

lemma conjugacy (hu : Realizes ρ q u) (h : Law ρ μ) :
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (chaos ρ q),
      (∀ a, U (wave ρ μ a) = u a) ∧
      ∀ n : ℤ, ∀ f, U (Lp.compMeasurePreserving _ (invariant h (n*q)) f) =
        multiplier n (chaos ρ q) (U f) := by
  obtain ⟨U,hU⟩ := equivalence hu h
  refine ⟨U,hU,fun n => ?_⟩
  apply extend_eq (U.toLinearIsometry.comp (Lp.compMeasurePreservingₗᵢ ℂ _ (invariant h (n*q))))
    ((multiplier n _).comp U.toLinearIsometry) (total_waves (ρ:=ρ) (μ:=μ))
  intro a
  change U (Lp.compMeasurePreservingₗᵢ ℂ _ (invariant h (n*q)) (wave ρ μ a)) = multiplier n _ (U _)
  rw [wave_eff h,hU,hU,series_eff hu]

end SpectralMultiplicity.Raj
