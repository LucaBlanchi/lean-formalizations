module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section

namespace Matrices
open Set Filter RestrictedProduct
open scoped Classical
noncomputable section

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (S : Finset ι)

abbrev RestrictedPiece := RestrictedProduct G (fun i => (K i : Set (G i)))
  (𝓟 ((S : Set ι)ᶜ))

def restrictedPieceEquiv : RestrictedPiece G K S ≃*
    (∀ i : S, G i.val) × (∀ i : {i : ι // i ∉ S}, K i.val) where
  toFun x := (fun i => x i.val,fun i => ⟨x i.val,x.property i.property⟩)
  invFun x := ⟨fun i => if h : i ∈ S then x.1 ⟨i,h⟩ else (x.2 ⟨i,h⟩).val,
    by
      intro i hi
      change (if h : i ∈ S then x.1 ⟨i,h⟩ else (x.2 ⟨i,h⟩).val) ∈ K i
      have hi' : i ∉ S := hi
      rw [dite_eq_right hi']
      exact (x.2 ⟨i,hi⟩).property⟩
  left_inv x := by
    ext i
    change (if h : i ∈ S then x i else x i) = x i
    split_ifs <;>rfl
  right_inv x := by
    apply Prod.ext
    · funext i
      change (if h : i.val ∈ S then x.1 ⟨i.val,h⟩ else (x.2 ⟨i.val,h⟩).val) = x.1 i
      simp only [dite_eq_left i.property]
    · funext i
      apply Subtype.ext
      change (if h : i.val ∈ S then x.1 ⟨i.val,h⟩ else (x.2 ⟨i.val,h⟩).val) = (x.2 i).val
      simp only [dite_eq_right i.property]
  map_mul' x y := by rfl

def restrictedPieceContinuousEquiv : RestrictedPiece G K S ≃ₜ*
    (∀ i : S, G i.val) × (∀ i : {i : ι // i ∉ S}, K i.val) where
  __ := restrictedPieceEquiv G K S
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi fun i => RestrictedProduct.continuous_eval i.val
    · exact continuous_pi fun i => Continuous.subtype_mk
        (RestrictedProduct.continuous_eval i.val) _
  continuous_invFun := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro i
    by_cases hi : i ∈ S
    · change Continuous (fun x : (∀ j : S, G j.val) × (∀ j : {j : ι // j ∉ S}, K j.val) => (if h : i ∈ S then x.1 ⟨i,h⟩ else (x.2 ⟨i,h⟩).val : G i))
      simp only [dite_eq_left hi]
      exact (continuous_apply (⟨i,hi⟩ : S)).comp continuous_fst
    · change Continuous (fun x : (∀ j : S, G j.val) × (∀ j : {j : ι // j ∉ S}, K j.val) => (if h : i ∈ S then x.1 ⟨i,h⟩ else (x.2 ⟨i,h⟩).val : G i))
      simp only [dite_eq_right hi]
      exact continuous_subtype_val.comp ((continuous_apply (⟨i,hi⟩ : {j : ι // j ∉ S})).comp continuous_snd)

end
end Matrices
