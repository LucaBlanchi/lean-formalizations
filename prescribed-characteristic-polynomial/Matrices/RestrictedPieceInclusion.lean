module

public import Matrices.RestrictedGroupPiece

@[expose] public section

namespace Matrices
open Set Filter RestrictedProduct Topology
open scoped Classical
noncomputable section

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (S : Finset ι)

 theorem finitePiece_le : cofinite ≤ 𝓟 ((S : Set ι)ᶜ) :=
  le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite

def restrictedPieceInclusion : RestrictedPiece G K S →*
    RestrictedProduct G (fun i => (K i : Set (G i))) cofinite where
  toFun := RestrictedProduct.inclusion G (fun i => (K i : Set (G i))) (finitePiece_le S)
  map_one' := rfl
  map_mul' _ _ := rfl

 theorem restrictedPieceInclusion_open (hK : ∀ i, IsOpen (K i : Set (G i))) :
    IsOpenEmbedding (restrictedPieceInclusion G K S) :=
  RestrictedProduct.isOpenEmbedding_inclusion_principal hK (finitePiece_le S)

def restrictedProductChart :
    ((∀ i : S, G i.val) × (∀ i : {i : ι // i ∉ S}, K i.val)) →*
      RestrictedProduct G (fun i => (K i : Set (G i))) cofinite :=
  (restrictedPieceInclusion G K S).comp (restrictedPieceEquiv G K S).symm.toMonoidHom

 theorem restrictedProductChart_open (hK : ∀ i, IsOpen (K i : Set (G i))) :
    IsOpenEmbedding (restrictedProductChart G K S) :=
  (restrictedPieceInclusion_open G K S hK).comp
    (restrictedPieceContinuousEquiv G K S).symm.toHomeomorph.isOpenEmbedding


omit [∀ i, TopologicalSpace (G i)] in
 theorem restrictedProductChart_apply
    (x : (∀ i : S, G i.val) × (∀ i : {i : ι // i ∉ S}, K i.val)) (i : ι) :
    restrictedProductChart G K S x i =
      (if h : i ∈ S then x.1 ⟨i,h⟩ else (x.2 ⟨i,h⟩).val : G i) := rfl

omit [∀ i, TopologicalSpace (G i)] in
 theorem restrictedProductChart_standard :
    restrictedProductChart G K S ''
      ((Set.pi univ (fun i : S => (K i.val : Set (G i.val)))) ×ˢ univ) =
        {g : RestrictedProduct G (fun i => (K i : Set (G i))) cofinite | ∀ i, g i ∈ K i} := by
  ext g
  constructor
  · rintro ⟨⟨x,y⟩,hx,rfl⟩ i
    rw [restrictedProductChart_apply]
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      exact hx.1 ⟨i,hi⟩ (mem_univ _)
    · rw [dite_eq_right hi]
      exact (y ⟨i,hi⟩).property
  · intro hg
    let gp : RestrictedPiece G K S := ⟨g.val,by intro i _;exact hg i⟩
    refine ⟨restrictedPieceEquiv G K S gp,⟨?_,mem_univ _⟩,?_⟩
    · intro i _
      exact hg i.val
    · change RestrictedProduct.inclusion G (fun i => (K i : Set (G i))) (finitePiece_le S)
        ((restrictedPieceEquiv G K S).symm ((restrictedPieceEquiv G K S) gp)) = g
      rw [MulEquiv.symm_apply_apply]
      ext i
      rfl

end
end Matrices
