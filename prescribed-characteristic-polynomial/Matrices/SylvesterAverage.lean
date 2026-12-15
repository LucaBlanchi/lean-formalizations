module

public import Matrices.ShiftAverage
public import Matrices.IntegralBlock
public import Matrices.TransportVolume

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- §3, one off-diagonal block with a fixed lower-order shift. -/
theorem sylvester_average [Countable (integralBlock ι κ)]
    (μ : Measure (Matrix ι κ ℝ)) [hμ : μ.IsAddHaarMeasure] [hfin : SFinite μ]
    {s : Set (Matrix ι κ ℝ)} (hs : IsAddFundamentalDomain (integralBlock ι κ) s μ)
    (hu : μ s = 1)
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (W : Matrix ι κ ℝ) {K : Set (Matrix ι κ ℝ)} (hK : MeasurableSet K) :
    (∫⁻ X in s, ∑' Z : integralBlock ι κ, K.indicator (fun _ => (1 : ℝ≥0∞))
      (R * (Z.val + sylvester B C X + W) * S) ∂μ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) * μ K := by
  let hBorel : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hm := (matrix_transport R S).continuous_of_finiteDimensional.measurable
  have hf : Measurable ((matrix_transport R S ⁻¹' K).indicator (1 : Matrix ι κ ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (hK.preimage hm)
  have he := @shifted_average (Matrix ι κ ℝ) _ _ hBorel _ μ hμ hfin _ _ _ hs (by simp [hu]) (by simp [hu])
    (sylvester B C).toAddMonoidHom (sylvester B C).continuous_of_finiteDimensional.measurable
    (sylvester_bijective hp).2 (sylvester_integral hb hc) _ hf W
  rw [lintegral_indicator_one (hK.preimage hm), matrix_transport_preimage μ hR hS] at he
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro X
  apply tsum_congr
  intro Z
  let Y := Z.val + sylvester B C X + W
  change _ = (matrix_transport R S ⁻¹' K).indicator (1 : Matrix ι κ ℝ → ℝ≥0∞) Y
  by_cases h : R * Y * S ∈ K
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show Y ∈ matrix_transport R S ⁻¹' K from h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show Y ∉ matrix_transport R S ⁻¹' K from h)]
end Matrices
