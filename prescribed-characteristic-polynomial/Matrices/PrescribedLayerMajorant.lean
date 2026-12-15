module

public import Matrices.PrescribedLayerGroup

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory LocalOrder Polynomial
open scoped ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a k N : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

theorem layer_majorant (P : PowerOrder (𝓞 K) k) (b : PowerBasis ℚ K)
    (htheta : algebraMap (𝓞 K) K P.θ = b.gen) (ha : 0 < a)
    {B : Matrix (Fin n) (Fin n) ℚ}
    (hb : ∀ x,rationalCoords e (B *ᵥ x) = b.gen • rationalCoords e x)
    (hn : n ≤ N) (hn' : a*(k+1) ≤ N) {T : ℝ} (ht : 0 < T)
    {f : LayerGroup n → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ g,f g ≠ 0 → LayerTest B T g) {C : ℝ≥0∞}
    (hc : ∀ g,Representative P.R.toAddSubgroup.index g →
      (∫⁻ h,f (g * layerAction e h) ∂canonicalAdelicHaar K a) ≤ C) :
    let m := P.R.toAddSubgroup.index
    (∫⁻ g,f g ∂layerHaar n) ≤
      orbitCost N a (finrank ℚ K) T (Algebra.discr ℚ b.basis : ℝ) *
      (((m : ℝ≥0∞)^(a^2) * m.divisors.card^localExponent N) * C) := by
  intro m
  rw [layerHaar,lintegral_prod _ hf.aemeasurable]
  refine arch_gl_integral ha (rationalCoords e) b hb (by simpa using hn) ht
    hf.lintegral_prod_right' ?_ ?_
  · intro G hG
    by_contra he
    have hz (c) : f (G,c) = 0 := by
      by_contra h
      exact he (hs _ h).1
    simp [hz] at hG
  intro G
  let L (h : ArchAdelicGL K a) := G * archAction (rationalCoords e) h
  have hL : Measurable L := measurable_const.mul (measurable_archAction _)
  have he : Measurable (fun z : ArchAdelicGL K a × FiniteAdelicGL ℚ n => f (L z.1,z.2)) :=
    hf.comp ((hL.comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (f:=fun h c => f (L h,c)) he.aemeasurable]
  refine (finiteCoords e).finite_orbital P hn' _ ?_ ?_ C ?_
  · exact (hf.comp ((hL.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right'
  · intro c hh
    by_contra ht'
    have hz (x) : f (L x,c) = 0 := by
      by_contra h
      exact ht' (finite_stable e P (by rw [htheta];exact hb) c (hs _ h).2)
    simp [hz] at hh
  intro c hc'
  have hu := layer_fibre_normalize e hc G c ((finiteCoords e).regular_integral P hc')
  rw [layer_fibre e hf] at hu
  rw [lintegral_lintegral_swap]
  · exact hu
  exact (hf.comp ((hL.comp measurable_snd).prodMk
    (measurable_const.mul ((finiteCoords e).continuous_action.measurable.comp measurable_fst)))).aemeasurable

end
end Matrices.Prescribed
