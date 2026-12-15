module

public import Matrices.CentralizerCutoff
public import Matrices.CentralizerSquare

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def centralizerTail (K : Type*) [Field K] [NumberField K] (n : ℕ) (X : ℝ) :
    Set (AdelicGL K n) :=
  {g | ∀ v : HeightOneSpectrum (𝓞 K), X < (ringChar (𝓞 K ⧸ v.asIdeal):ℝ) →
       additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v)}

def CentralizerSupport (g : AdelicGL K n) (T A C : ℝ) : Prop :=
  additiveArchDet (adelicGLProduct K n g).1 ≤ ENNReal.ofReal (T^A) ∧
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ T^C ∧
    ∀ i j, ((q : AdeleRing (𝓞 K) K) * g.val i j).2 ∈ (additiveIntegralMap (𝓞 K) K).range

theorem centralizer_square_band (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure]
    (h : AdelicGL K n) {T A B C : ℝ} (hT : 1 ≤ T)
    (hh : adelicAdditiveModule h ≤ T^B)
    {φ : AdelicGL K n → ℝ≥0∞} (hφ : Measurable φ)
    (hs : ∀ g, φ g ≠ 0 → CentralizerSupport g T A C) :
    ∫⁻ g in centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)},
       ENNReal.ofReal (adelicAdditiveModule g / adelicAdditiveModule h)^n *
         (∑' z : GL (Fin n) K, φ (g * principalGLMap (𝓞 K) K n z * h⁻¹)) ∂μ ≤
      ∫⁻ x in centralizerTail K n (T^(max C (C*(n*Module.finrank ℚ K:ℕ)+A+2*B))),
        ENNReal.ofReal (adelicAdditiveModule x)^n * φ x ∂μ := by
  rw [centralizer_square_unfold μ h measurableSet_Icc hφ]
  let S := {g : AdelicGL K n | adelicAdditiveModule g * adelicAdditiveModule h ∈
                                 Set.Icc (T^(-B)) (T^B)}
  let f := fun g : AdelicGL K n => ENNReal.ofReal (adelicAdditiveModule g)^n * φ g
  let L := centralizerTail K n (T^(max C (C*(n*Module.finrank ℚ K:ℕ)+A+2*B)))
  have hm : MeasurableSet {g | φ g ≠ 0} := hφ (measurableSet_singleton (0:ℝ≥0∞)).compl
  have hsubset : {g | φ g ≠ 0} ∩ S ⊆ L := by
    intro g hg
    obtain ⟨ha,q,hq,hden,hi⟩ := hs g hg.1
    have ht : T^(-2*B) ≤ adelicAdditiveModule g := by
      have hp : 0 < T := by linarith
      rw [← mul_le_mul_iff_left₀ (by positivity : 0 < T^B),← Real.rpow_add hp,
        show -2*B+B = -B by ring]
      exact hg.2.1.trans (mul_le_mul_of_nonneg_left hh (adelicAdditiveModule_pos g).le)
    exact centralizer_square_cutoff_pow g q hq hi hT hden ha ht
  have hf : ({g | φ g ≠ 0}).indicator f = f := by
    funext g
    by_cases hg : φ g = 0 <;> simp [Set.indicator,f,hg]
  exact ((setLIntegral_indicator (μ:=μ) (t:=S) hm f).symm.trans
    (congrArg (fun w => ∫⁻ x in S, w x ∂μ) hf)).ge.trans (lintegral_mono' (Measure.restrict_mono hsubset le_rfl) (le_refl f))

end
end Matrices
