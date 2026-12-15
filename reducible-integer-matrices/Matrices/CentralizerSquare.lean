module

public import Matrices.CentralizerScale

@[expose] public section

namespace Matrices
open NumberField MeasureTheory Matrix
open scoped ENNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def centralizerPrincipalEquiv (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    GL (Fin n) K ≃ principalGL (𝓞 K) K n :=
  Equiv.ofBijective (fun z => ⟨(principalGLMap (𝓞 K) K n z)⁻¹,⟨z⁻¹,map_inv _ _⟩⟩) (by
    constructor
    · intro z w hz
      have hh := inv_injective (congrArg Subtype.val hz)
      apply Units.ext
      ext i j
      let w := Classical.choice (inferInstance : Nonempty (InfinitePlace K))
      let _ : Nontrivial (AdeleRing (𝓞 K) K) := ⟨0,1,fun h =>
        (zero_ne_one : (0 : w.Completion) ≠ 1) (congrArg (fun x : AdeleRing (𝓞 K) K => x.1 w) h)⟩
      exact (algebraMap K (AdeleRing (𝓞 K) K)).injective
        (congrArg (fun x : AdelicGL K n => x.val i j) hh)
    · rintro ⟨z,w,rfl⟩
      exact ⟨w⁻¹,Subtype.ext (by dsimp only; rw [map_inv,inv_inv])⟩)

theorem centralizer_unfold (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure]
    {f : AdelicGL K n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g in centralizerCell K n, ∑' z : GL (Fin n) K,
       f (g * principalGLMap (𝓞 K) K n z) ∂μ = ∫⁻ x, f x ∂μ := by
  have := adelicGL_inv μ
  rw [← lintegral_indicator (centralizerCell_measurable K n),← lintegral_inv_eq_self,
    ← lintegral_inv_eq_self f,
    (adelicPrincipalDomain_fundamental K n μ).lintegral_eq_tsum'' (fun g => f g⁻¹),← lintegral_tsum]
  · rw [← lintegral_indicator (adelicPrincipalDomain_measurable K n)]
    apply lintegral_congr
    intro g
    by_cases h : g ∈ adelicPrincipalDomain K n
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (by simpa [centralizerCell] using h :
        g⁻¹ ∈ centralizerCell K n)]
      rw [← (centralizerPrincipalEquiv K n).tsum_eq]
      apply tsum_congr
      intro z
      change f (g⁻¹ * principalGLMap (𝓞 K) K n z) =
        f ((principalGLMap (𝓞 K) K n z)⁻¹ * g)⁻¹
      rw [_root_.mul_inv_rev,inv_inv]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (by simpa [centralizerCell] using h :
      g⁻¹ ∉ centralizerCell K n)]
  intro γ
  exact (hf.comp (measurable_const_mul γ.val).inv).aemeasurable

theorem centralizer_square_unfold (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure]
    (h : AdelicGL K n) {I : Set ℝ} (hI : MeasurableSet I)
    {φ : AdelicGL K n → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ g in centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ I},
       ENNReal.ofReal (adelicAdditiveModule g / adelicAdditiveModule h)^n *
         (∑' z : GL (Fin n) K, φ (g * principalGLMap (𝓞 K) K n z * h⁻¹)) ∂μ =
      ∫⁻ x in {x | adelicAdditiveModule x * adelicAdditiveModule h ∈ I},
        ENNReal.ofReal (adelicAdditiveModule x)^n * φ x ∂μ := by
  have := adelicGL_right μ
  let S := {x : AdelicGL K n | adelicAdditiveModule x * adelicAdditiveModule h ∈ I}
  have hS : MeasurableSet S := (adelicAdditiveModule_measurable.mul_const _) hI
  let f := S.indicator (fun x => ENNReal.ofReal (adelicAdditiveModule x)^n * φ x)
  have hf : Measurable f :=
    ((adelicAdditiveModule_measurable.ennreal_ofReal.pow_const n).mul hφ).indicator hS
  have hband : MeasurableSet {g : AdelicGL K n | adelicAdditiveModule g ∈ I} :=
    adelicAdditiveModule_measurable hI
  rw [← lintegral_indicator hS,← lintegral_mul_right_eq_self f h⁻¹,
    ← centralizer_unfold μ (f := fun x => f (x*h⁻¹)) (hf.comp (measurable_mul_const h⁻¹)),
    Set.inter_comm,← setLIntegral_indicator hband]
  apply lintegral_congr
  intro g
  by_cases hg : adelicAdditiveModule g ∈ I
  · rw [Set.indicator_of_mem (show g ∈ {x | adelicAdditiveModule x ∈ I} from hg),
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    let y := principalGLMap (𝓞 K) K n z
    have hy : adelicAdditiveModule y = 1 := adelicAdditiveModule_principal ⟨y,z,rfl⟩
    have hy' : adelicAdditiveModule (g * y * h⁻¹) = adelicAdditiveModule g / adelicAdditiveModule h := by
      rw [eq_div_iff (adelicAdditiveModule_pos h).ne',← map_mul,mul_assoc (g*y),inv_mul_cancel,
        mul_one,map_mul,hy,mul_one]
    have hs : g * y * h⁻¹ ∈ S := by
      unfold S
      rw [Set.mem_ofPred_eq,hy',div_mul_cancel₀ _ (adelicAdditiveModule_pos h).ne']
      exact hg
    dsimp only [f]
    rw [Set.indicator_of_mem hs,hy']
  rw [Set.indicator_of_notMem (show g ∉ {x | adelicAdditiveModule x ∈ I} from hg)]
  symm
  apply ENNReal.tsum_eq_zero.mpr
  intro z
  apply Set.indicator_of_notMem
  let y := principalGLMap (𝓞 K) K n z
  have hy : adelicAdditiveModule y = 1 := adelicAdditiveModule_principal ⟨y,z,rfl⟩
  change adelicAdditiveModule (g * y * h⁻¹) * adelicAdditiveModule h ∉ I
  rw [← map_mul,mul_assoc (g*y),inv_mul_cancel,mul_one,map_mul,hy,mul_one]
  exact hg

end
end Matrices
