module

public import Matrices.BlockUnipotentRight
public import Matrices.BlockUnipotentMap
public import Matrices.TriangularGroupReduction
public import Matrices.ExactCell

@[expose] public section

namespace Matrices
open Matrix Finset Function Set
open scoped Classical
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) {R S : Type*} [CommRing R] [CommRing S]

 theorem unipotentToCoordinates_one : unipotentToCoordinates m R 1 = 0 := by
  funext a
  apply Matrix.ext
  intro i j
  change (1:Matrix (BlockIndex m) (BlockIndex m) R) ⟨a.val.1,i⟩ ⟨a.val.2,j⟩ = 0
  simp [a.property.ne]

 theorem unipotentFromCoordinates_zero : unipotentFromCoordinates m R 0 = 1 := by
  apply (unipotentCoordinatesEquiv m R).symm.injective
  change unipotentToCoordinates m R (unipotentFromCoordinates m R 0) = unipotentToCoordinates m R 1
  exact ((unipotentCoordinatesEquiv m R).left_inv 0).trans (unipotentToCoordinates_one m).symm

 def rectangularMap (f : R →+* S) (a : UpperPair r) :
    Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R →+
      Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) S where
  toFun x := x.map f
  map_zero' := by ext;simp
  map_add' x y := by ext;simp

 def unipotentCoordinateCell (D : ∀ a : UpperPair r,
    Set (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) S)) : Set (blockUnipotent m S) :=
  {g | ∀ a, unipotentToCoordinates m S g a ∈ D a}

 theorem unipotentCoordinateCell_exists (f : R →+* S)
    (D : ∀ a : UpperPair r, Set (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) S))
    (hD : ∀ a, ExactCell (rectangularMap m f a).range (D a))
    (g : blockUnipotent m S) :
    ∃ γ : (unipotentMap m f).range, γ.val*g ∈ unipotentCoordinateCell m D := by
  apply triangular_group_reduction (unipotentMap m f).range
    (unipotentToCoordinates m S) D separation ?_ g
  intro a x
  obtain ⟨q,hq,_⟩ := hD a (unipotentToCoordinates m S x a)
  obtain ⟨Q,hQ⟩ := q.property
  let z : UnipotentCoordinates m R := update 0 a Q
  let δ := unipotentFromCoordinates m R z
  let γ : (unipotentMap m f).range := ⟨unipotentMap m f δ,⟨δ,rfl⟩⟩
  have he : γ.val = unipotentFromCoordinates m S (update 0 a q.val) := by
    change unipotentMap m f (unipotentFromCoordinates m R z) = _
    rw [unipotentMap_fromCoords]
    congr 1
    funext b
    by_cases hb : b=a
    · subst b
      simpa only [z,update_self,rectangularMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using hQ
    · simp [z,update_of_ne hb,Matrix.map_zero]
  have hzero : unipotentRightCoordinates x 0 = unipotentToCoordinates m S x := by
    unfold unipotentRightCoordinates
    rw [unipotentFromCoordinates_zero,one_mul]
  refine ⟨γ,?_,?_⟩
  · change unipotentToCoordinates m S (γ.val*x) a ∈ D a
    rw [he]
    change unipotentRightCoordinates x (update 0 a q.val) a ∈ D a
    obtain ⟨c,hc⟩ := unipotentRightCoordinates_fibre x a 0
    have hc0 := hc 0
    have hu : update (0 : UnipotentCoordinates m S) a 0 = 0 := by
      funext b
      by_cases hb : b=a
      · subst b;simp
      · simp [update_of_ne hb]
    rw [hu,add_zero,hzero] at hc0
    rw [hc,←hc0,add_comm]
    exact hq
  · intro b hba hle
    rw [he]
    change unipotentRightCoordinates x (update 0 a q.val) b = _
    rw [unipotentRightCoordinates_update x a b hba hle,hzero]

end
end Matrices
