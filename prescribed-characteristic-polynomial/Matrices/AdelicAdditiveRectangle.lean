module

public import Matrices.AdelicAdditiveFiniteScale

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory IsDedekindDomain
open scoped Classical ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a : ℕ}

def additiveRectangle (S : Set (Fin a → InfiniteAdeleRing K)) (V : Set (Fin a → FinRing K)) :
    Set (AdelicVector K a) := {x | (fun i => (x i).1) ∈ S ∧ (fun i => (x i).2) ∈ V}

theorem additiveRectangle_mass (S : Set (Fin a → InfiniteAdeleRing K)) (V : Set (Fin a → FinRing K)) :
    adelicVectorHaar K a (additiveRectangle S V) =
      (adelicSqrtDiscr K)⁻¹ ^ a * (additiveArchVector K a S * additiveFiniteVector K a V) := by
  let μ := (additiveArchHaar K).prod (additiveFiniteHaar (𝓞 K) K)
  have hc : SigmaFinite ((adelicSqrtDiscr K)⁻¹ • μ) :=
    inferInstanceAs (SigmaFinite (additiveAdeleHaar (𝓞 K) K))
  let p := measurePreserving_arrowProdEquivProdArrow _ _ (Fin a)
    (fun _ => additiveArchHaar K) (fun _ => additiveFiniteHaar (𝓞 K) K)
  let e := MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeleRing K) (FinRing K) (Fin a)
  change (Measure.pi (fun _ : Fin a => (adelicSqrtDiscr K)⁻¹ • μ)) (e ⁻¹' (S ×ˢ V)) = _
  rw [additive_pi_scale,Fintype.card_fin,Measure.smul_apply,smul_eq_mul,← e.map_apply]
  exact congrArg (_ * ·) ((congrArg (fun f => f (S ×ˢ V)) p.map_eq).trans (Measure.prod_prod S V))

theorem additiveFiniteAction (g : AdelicGL K a) (x : AdelicVector K a) :
    (fun i => (adelicVectorAction g x i).2) =
      (adelicGLProduct K a g).2.val *ᵥ (fun i => (x i).2) := by
  funext i
  change (∑ j, g.val i j * x j).2 = _
  erw [Prod.snd_sum]
  rfl

theorem additiveRectangle_image (g : AdelicGL K a)
    (S : Set (Fin a → InfiniteAdeleRing K)) (V : Set (Fin a → FinRing K)) :
    adelicVectorAction g '' additiveRectangle S V =
      additiveRectangle ((adelicGLProduct K a g).1.val.mulVec '' S)
        ((adelicGLProduct K a g).2.val.mulVec '' V) := by
  ext x
  constructor
  · rintro ⟨y,⟨hs,hv⟩,rfl⟩
    exact ⟨⟨_,hs,(additiveArchAction g y).symm⟩,⟨_,hv,(additiveFiniteAction g y).symm⟩⟩
  · rintro ⟨⟨y,hy,he⟩,⟨z,hz,hf⟩⟩
    let w : AdelicVector K a := fun i => (y i,z i)
    refine ⟨w,⟨hy,hz⟩,?_⟩
    funext i
    exact Prod.ext (congrFun ((additiveArchAction g w).trans he) i)
      (congrFun ((additiveFiniteAction g w).trans hf) i)

end
end Matrices.Prescribed
