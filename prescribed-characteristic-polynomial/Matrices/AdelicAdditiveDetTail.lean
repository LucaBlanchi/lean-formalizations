module

public import Matrices.AdelicAdditiveTail

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveTail_module (g : AdelicGL K n) (h : ∀ i, additiveGLAt n i g ∈ additiveTail n i) :
    adelicAdditiveModule g = 1 := by
  have he : adelicVectorAction g '' adelicVectorCell K n = adelicVectorCell K n := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun x hx => additiveTail_preserve g h hx)) ?_
    intro x hx
    refine ⟨_,additiveTail_preserve g⁻¹ (fun i => ?_) hx,(adelicVectorAction g).apply_symm_apply x⟩
    rw [map_inv]
    exact (additiveTail n i).inv_mem (h i)
  change (adelicVectorHaar K n (adelicVectorAction g '' adelicVectorCell K n)).toReal = 1
  rw [he,adelicVectorHaar_cell,ENNReal.toReal_one]

theorem additiveTail_scalar (g : AdelicGL K n) (h : ∀ i, additiveGLAt n i g ∈ additiveTail n i) :
    Set.MapsTo (fun x => (GeneralLinearGroup.det g).val * x)
      (additiveAdeleCell (𝓞 K) K) (additiveAdeleCell (𝓞 K) K) := by
  obtain ⟨ha,hf⟩ := additiveTail_entry g h
  have hh : g.val.det.1 = 1 := by
    exact ((RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).map_det g.val).trans
      (by exact (congrArg Matrix.det ha).trans det_one)
  let B := (additiveIntegralMap (𝓞 K) K).range
  let m : Matrix (Fin n) (Fin n) B := fun i j => ⟨(g.val i j).2,hf i j⟩
  have hi : g.val.det.2 ∈ B := by
    have he : g.val.det.2 = B.subtype m.det :=
      ((RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).map_det g.val).trans
        (B.subtype.map_det m).symm
    rw [he]
    exact m.det.property
  intro x hx
  exact ⟨show g.val.det.1 * x.1 ∈ additiveInfinityCell K from by rw [hh,one_mul]; exact hx.1,
    B.mul_mem hi hx.2⟩

theorem additiveTail_det (g : AdelicGL K n) (h : ∀ i, additiveGLAt n i g ∈ additiveTail n i) :
    adelicScalarModule (GeneralLinearGroup.det g) = 1 := by
  have he : (fun x => (GeneralLinearGroup.det g).val * x) '' additiveAdeleCell (𝓞 K) K =
      additiveAdeleCell (𝓞 K) K := by
    refine Set.Subset.antisymm (additiveTail_scalar g h).image_subset ?_
    intro x hx
    refine ⟨_,additiveTail_scalar g⁻¹ (fun i => ?_) hx,by dsimp only; rw [← mul_assoc,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,one_mul]⟩
    rw [map_inv]
    exact (additiveTail n i).inv_mem (h i)
  rw [adelicScalarModule_apply,he,additiveAdeleHaar_cell,ENNReal.toReal_one]

end
end Matrices
