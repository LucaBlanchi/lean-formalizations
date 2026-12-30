module

public import Proofs.Representation
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! A degree of a cochain complex is recorded as the previous cochain
module and the differential into cocycles. Invariants in the latter
are exactly the cocycles of the invariant complex. -/
@[expose] public noncomputable section

namespace NonNormalTower

/-- Name this instance uniformly in the independent statement and proof modules. -/
theorem ringIdSurj (R : Type) [CommRing R] : RingHomSurjective (RingHom.id R) := inferInstance

attribute [local instance] ringIdSurj

open Classical Module

variable {Q A B R : Type} [Group Q] [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B]

structure Deck (Q R A B : Type) [Group Q] [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] where
  src : Q →* Module.End R A
  tgt : Q →* Module.End R B
  δ : A →ₗ[R] B
  equivariant : ∀ g a, δ (src g a) = tgt g (δ a)

namespace Deck

variable (C : Deck Q R A B)

abbrev upstairs := B ⧸ LinearMap.range C.δ

def restricted (S : Subgroup Q) : linFixed C.src S →ₗ[R] linFixed C.tgt S :=
  C.δ.restrict fun a ha g hg => by rw [←C.equivariant,ha g hg]

abbrev downstairs (S : Subgroup Q) := linFixed C.tgt S ⧸ LinearMap.range (C.restricted S)

def action : Q →* Module.End R C.upstairs where
  toFun g := (LinearMap.range C.δ).mapQ (LinearMap.range C.δ) (C.tgt g) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨C.src g a,C.equivariant g a⟩)
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.mapQ_apply,map_one]; rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.mapQ_apply,map_mul]
    rfl

lemma action_mk (g : Q) (b : B) :
    C.action g ((LinearMap.range C.δ).mkQ b) = (LinearMap.range C.δ).mkQ (C.tgt g b) := rfl

def descend (S : Subgroup Q) : C.downstairs S →ₗ[R] C.upstairs :=
  (LinearMap.range (C.restricted S)).mapQ (LinearMap.range C.δ) (linFixed C.tgt S).subtype
    (by rintro _ ⟨a,rfl⟩; exact ⟨a,rfl⟩)

lemma descend_mk (S : Subgroup Q) (b : linFixed C.tgt S) :
    C.descend S ((LinearMap.range (C.restricted S)).mkQ b) = (LinearMap.range C.δ).mkQ b.val := rfl

def inclusion (S : Subgroup Q) : C.downstairs S →ₗ[R] linFixed C.action S :=
  (C.descend S).codRestrict _ (by
    intro z g hg
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ z
    rw [C.descend_mk,C.action_mk,y.property g hg])

end Deck

end NonNormalTower
