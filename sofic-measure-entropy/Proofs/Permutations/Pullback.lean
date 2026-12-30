module
public import Proofs.Permutations.Moment
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

open MeasureTheory Topology
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T U : X → X}

def shift (hT : MeasurePreserving T μ μ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ T hT

def embed (μ : Measure X) [IsProbabilityMeasure μ] : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ

theorem embed_sq (f : C(X,ℝ)) : ‖embed μ f‖^2 = ∫ x, (f x)^2 ∂μ := by
  unfold embed
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f] with x hx
  rw [Real.inner_apply]
  rw [hx, sq]

theorem embed_mean (f : C(X,ℝ)) :
    inner ℝ (embed μ f) (embed μ 1) = ∫ x, f x ∂μ := by
  unfold embed
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (1 : C(X,ℝ))] with x hx hy
  rw [Real.inner_apply,hx,hy]
  simp

theorem embed_shift (f : C(X,ℝ)) (hT : MeasurePreserving T μ μ) (hc : Continuous T) :
    shift hT (embed μ f) = embed μ (f.comp ⟨T,hc⟩) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (embed μ f) hT).trans ?_
  exact (hT.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f)).trans
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (f.comp ⟨T,hc⟩)).symm

end SoficEntropy.Permutations
