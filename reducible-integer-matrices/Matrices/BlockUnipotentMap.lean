module

public import Matrices.BlockUnipotentProduct

@[expose] public section

namespace Matrices
open Matrix
open scoped Classical
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) {R S : Type*} [CommRing R] [CommRing S]

def unipotentMap (f : R →+* S) : blockUnipotent m R →* blockUnipotent m S where
  toFun g := ⟨GeneralLinearGroup.map f g.val,by
    constructor
    · intro i j hij
      apply Matrix.ext
      intro a b
      change f (unpackBlock g.val.val i j a b) = 0
      rw [g.property.1 i j hij]
      exact f.map_zero
    · intro i
      apply Matrix.ext
      intro a b
      change f (unpackBlock g.val.val i i a b) = (1:Matrix (Fin (m i)) (Fin (m i)) S) a b
      rw [g.property.2 i]
      simp only [Matrix.one_apply]
      split_ifs <;> simp⟩
  map_one' := by apply Subtype.ext;exact map_one (GeneralLinearGroup.map f)
  map_mul' g h := by apply Subtype.ext;exact map_mul (GeneralLinearGroup.map f) g.val h.val

 theorem unipotentMap_coords (f : R →+* S) (g : blockUnipotent m R) (a : UpperPair r) :
    unipotentToCoordinates m S (unipotentMap m f g) a =
      (unipotentToCoordinates m R g a).map f := rfl

 theorem unipotentMap_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (unipotentMap m f) := by
  intro g h he
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply hf
  exact congrArg (fun u : blockUnipotent m S => u.val.val i j) he

 theorem unipotentMap_fromCoords (f : R →+* S) (x : UnipotentCoordinates m R) :
    unipotentMap m f (unipotentFromCoordinates m R x) =
      unipotentFromCoordinates m S (fun a => (x a).map f) := by
  apply (unipotentCoordinatesEquiv m S).symm.injective
  funext a
  change (unipotentToCoordinates m R (unipotentFromCoordinates m R x) a).map f =
    unipotentToCoordinates m S (unipotentFromCoordinates m S (fun a => (x a).map f)) a
  rw [show unipotentToCoordinates m R (unipotentFromCoordinates m R x) = x from
    (unipotentCoordinatesEquiv m R).left_inv x,
    show unipotentToCoordinates m S (unipotentFromCoordinates m S (fun a => (x a).map f)) =
      (fun a => (x a).map f) from (unipotentCoordinatesEquiv m S).left_inv _]

end
end Matrices
