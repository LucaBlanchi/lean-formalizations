module

public import Proofs.DenseCover

/-! Transport of the two consecutive coboundaries. -/
@[expose] public noncomputable section

namespace NonNormalTower.Cells

open Classical Module

variable {Γ E I J K R : Type} [Group Γ] [Group E] [CommRing R]
  [TopologicalSpace E] [IsTopologicalGroup E] (φ : Γ →* E)
  (dense : DenseRange φ) {H : Subgroup E} (ho : Open H)

def kernelPull (D : Rows Γ J K) :
    LinearMap.ker (cob R (cosets H) (pushRows φ D)) ≃ₗ[R]
      LinearMap.ker (cob R (cosets (H.comap φ)) D) := by
  let f := ((sheetPull φ dense ho J R).toLinearMap.domRestrict
    (LinearMap.ker (cob R (cosets H) (pushRows φ D)))).codRestrict
      (LinearMap.ker (cob R (cosets (H.comap φ)) D)) (by
        intro z
        change cob R _ D (sheetPull φ dense ho J R z.val) = 0
        rw [cob_commute,LinearMap.mem_ker.mp z.property,map_zero])
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext ((sheetPull φ dense ho J R).injective (congrArg Subtype.val he))
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (sheetPull φ dense ho J R).surjective x
    refine ⟨⟨z,?_⟩,rfl⟩
    rw [LinearMap.mem_ker,cob_commute,map_eq_zero_iff _ (sheetPull φ dense ho K R).injective] at hx
    exact hx

def Window.transport (W : Window Γ R I J K) :
    (W.push φ).cohomology H ≃ₗ[R] W.cohomology (H.comap φ) :=
  Submodule.Quotient.equiv _ _ (kernelPull φ dense ho W.upper) (by
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨sheetPull φ dense ho I R a,Subtype.ext (cob_commute φ dense ho W.lower a)⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := (sheetPull φ dense ho I R).surjective a
      exact ⟨_,⟨x,rfl⟩,Subtype.ext (cob_commute φ dense ho W.lower x).symm⟩)

end NonNormalTower.Cells
