module

public import Matrices.FibreIntegralFinite
public import Matrices.PrescribedLayerOrbital
public import Matrices.PrescribedRatUpper

@[expose] public section
namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory Polynomial LocalOrder
open scoped ENNReal
noncomputable section
variable {r N : ℕ} (p : Fin r → ℚ[X]) [∀ i,Fact (Irreducible (p i))]
    (n a : Fin r → ℕ)
local instance productOrbitalHaar_sigma (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    SigmaFinite (canonicalAdelicHaar K m) := by
  unfold canonicalAdelicHaar productAdelicHaar
  exact (adelicGLProduct K m).symm.toHomeomorph.measurableEmbedding.sigmaFinite_map

theorem product_layer_orbital
    (hm : ∀ i,(p i).Monic)
    (hi : ∀ i,∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ)=p i)
    (e : ∀ i,Fin (n i) ≃ Fin (a i) × FiniteIndex (AdjoinRoot (p i)))
    (ha : ∀ i,0<a i) (B : ∀ i,Matrix (Fin (n i)) (Fin (n i)) ℚ)
    (hb : ∀ i x,rationalCoords (e i) (B i *ᵥ x)=AdjoinRoot.root (p i) • rationalCoords (e i) x)
    (hn : ∀ i,n i≤N) {T : ℝ} (ht : 0<T)
    {f : Layers n → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ g,f g≠0 → ∀ i,LayerTest (B i) T (g i)) {C : ℝ≥0∞}
    (hc : ∀ g : Layers n,(∀ i,Representative (orderIndex (p i)) (g i)) →
      (∫⁻ h : ∀ i,AdelicGL (AdjoinRoot (p i)) (a i),
        f (fun i => g i*layerAction (e i) (h i))
          ∂Measure.pi (fun i => canonicalAdelicHaar (AdjoinRoot (p i)) (a i))) ≤
            (∏ i,adelicSqrtDiscr (AdjoinRoot (p i))^((a i)^2))*C) :
    (∫⁻ g,f g ∂layersHaar n) ≤
      (∏ i,cost N (p i).natDegree * ENNReal.ofReal T^((a i)^2*(p i).natDegree.choose 2) *
        ((orderIndex (p i)).divisors.card:ℝ≥0∞)^localExponent N)*C := by
  have h (i : Fin r) : FibreIntegralBound (layerHaar (n i))
      (canonicalAdelicHaar (AdjoinRoot (p i)) (a i))
      {g | LayerTest (B i) T g} {g | Representative (orderIndex (p i)) g}
      (fun g h => g*layerAction (e i) h)
      (adelicSqrtDiscr (AdjoinRoot (p i))^((a i)^2))
      (cost N (p i).natDegree * ENNReal.ofReal T^((a i)^2*(p i).natDegree.choose 2) *
        ((orderIndex (p i)).divisors.card:ℝ≥0∞)^localExponent N) := by
    intro φ D hφ hφs hφc
    exact layer_orbital (hm i) (hi i) (e i) (ha i) (hb i) (hn i) ht hφ hφs hφc
  exact fibre_integral_fin (fun i => layerHaar (n i))
    (fun i => canonicalAdelicHaar (AdjoinRoot (p i)) (a i)) h
    (fun i g => measurable_const.mul (layerAction_measurable (e i))) f C hf
    (fun g hg i _ => hs g hg i) (fun g hg => hc g (fun i => hg i (Set.mem_univ _)))
end
end Matrices.Prescribed
