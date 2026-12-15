module

public import Matrices.BlockUnipotentCell

@[expose] public section

namespace Matrices
open Matrix Finset Function Set
open scoped Classical
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) {R S : Type*} [CommRing R] [CommRing S]

 theorem unipotentCoordinateCell_free (f : R →+* S)
    (D : ∀ a : UpperPair r, Set (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) S))
    (hD : ∀ a, ExactCell (rectangularMap m f a).range (D a))
    (γ : (unipotentMap m f).range) (g : blockUnipotent m S)
    (hg : g ∈ unipotentCoordinateCell m D) (hh : γ.val*g ∈ unipotentCoordinateCell m D) : γ=1 := by
  let y := unipotentToCoordinates m S γ.val
  have hy (a : UpperPair r) : y a ∈ (rectangularMap m f a).range := by
    obtain ⟨δ,hδ⟩ := γ.property
    refine ⟨unipotentToCoordinates m R δ a,?_⟩
    change (unipotentToCoordinates m R δ a).map f = unipotentToCoordinates m S γ.val a
    rw [←unipotentMap_coords m f, hδ]
  have hz : ∀ d : ℕ, ∀ a : UpperPair r, separation a=d → y a=0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a ha
      have he := unipotentRightCoordinates_apply g y a
      have hrec : unipotentFromCoordinates m S y = γ.val := (unipotentCoordinatesEquiv m S).right_inv γ.val
      change unipotentToCoordinates m S (unipotentFromCoordinates m S y*g) a = _ at he
      rw [hrec] at he
      have hs : (∑ k ∈ Ioo a.val.1 a.val.2,
          unipotentBlock m S y a.val.1 k * unpackBlock g.val.val k a.val.2) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        obtain ⟨hik,hkj⟩ := Finset.mem_Ioo.mp hk
        rw [unipotentBlock_upper m S y _ _ hik,
          ih (separation ⟨(a.val.1,k),hik⟩) (by simp only [separation] at ha ⊢;omega) _ rfl,Matrix.zero_mul]
      rw [hs,add_zero] at he
      let q : (rectangularMap m f a).range := ⟨y a,hy a⟩
      have hq : q.val+unipotentToCoordinates m S g a ∈ D a := by rw [←he];exact hh a
      have h0 : (0 : (rectangularMap m f a).range).val+unipotentToCoordinates m S g a ∈ D a := by
        simpa using hg a
      exact congrArg Subtype.val ((hD a (unipotentToCoordinates m S g a)).unique hq h0)
  apply Subtype.ext
  apply (unipotentCoordinatesEquiv m S).symm.injective
  change y = unipotentToCoordinates m S 1
  rw [unipotentToCoordinates_one]
  funext a
  exact hz (separation a) a rfl

 theorem unipotentCoordinateCell_exact (f : R →+* S)
    (D : ∀ a : UpperPair r, Set (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) S))
    (hD : ∀ a, ExactCell (rectangularMap m f a).range (D a)) :
    ∀ g : blockUnipotent m S, ∃! γ : (unipotentMap m f).range,
      γ.val*g ∈ unipotentCoordinateCell m D := by
  intro g
  obtain ⟨γ,hγ⟩ := unipotentCoordinateCell_exists m f D hD g
  refine ⟨γ,hγ,?_⟩
  intro δ hδ
  have he : δ*γ⁻¹=1 := unipotentCoordinateCell_free m f D hD (δ*γ⁻¹) (γ.val*g) hγ
    (by simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_cancel_left] using hδ)
  exact mul_inv_eq_one.mp he

end
end Matrices
