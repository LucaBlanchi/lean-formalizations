module

public import Proofs.CellularSystem

/-! Identification of cohomology on finite coset sets with the
cohomology of invariant cochains. -/
@[expose] public noncomputable section
attribute [local instance] NonNormalTower.ringIdSurj

namespace NonNormalTower.Cells

open Classical Module

structure Window (E R I J K : Type) [Group E] [CommRing R] where
  lower : Rows E I J
  upper : Rows E J K
  chain : ∀ x, cob R (regular E) upper (cob R (regular E) lower x) = 0

namespace Window

variable {E R I J K : Type} [Group E] [CommRing R] (W : Window E R I J K)
  (H : Subgroup E)

lemma chain_cover (x : E ⧸ H → I → R) :
    cob R (cosets H) W.upper (cob R (cosets H) W.lower x) = 0 := by
  apply restrict_inj R H K
  rw [restrict_cob,restrict_cob,W.chain,map_zero]

def boundary :=
  (cob R (cosets H) W.lower).codRestrict (LinearMap.ker (cob R (cosets H) W.upper))
    (W.chain_cover H)

abbrev cohomology := LinearMap.ker (cob R (cosets H) W.upper) ⧸
  LinearMap.range (W.boundary H)

abbrev cocycles := LinearMap.ker (cob R (regular E) W.upper)

def action : E →* Module.End R W.cocycles where
  toFun g := (shift R E J g).restrict (by
    intro x hx
    rw [LinearMap.mem_ker,shift_cob,LinearMap.mem_ker.mp hx,map_zero])
  map_one' := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change shift R E J 1 z.val = z.val
    rw [map_one]; rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change shift R E J (g*h) z.val = shift R E J g (shift R E J h z.val)
    rw [map_mul]; rfl

def deck : Deck E R (E → I → R) W.cocycles where
  src := shift R E I
  tgt := W.action
  δ := (cob R (regular E) W.lower).codRestrict W.cocycles W.chain
  equivariant g x := Subtype.ext (shift_cob R W.lower g x)

def cocycleCover : LinearMap.ker (cob R (cosets H) W.upper) ≃ₗ[R] linFixed W.action H := by
  let f : LinearMap.ker (cob R (cosets H) W.upper) →ₗ[R] linFixed W.action H :=
    { toFun := fun x => ⟨⟨restrictRows R H J x.val,by
        rw [LinearMap.mem_ker,←restrict_cob,LinearMap.mem_ker.mp x.property,map_zero]⟩,
        fun g hg => Subtype.ext ((invariantEquiv R H J x.val).property g hg)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (restrict_inj R H J (congrArg (fun z : linFixed W.action H => z.val.val) he))
  · rintro ⟨⟨y,hy⟩,h⟩
    have hh : y ∈ linFixed (shift R E J) H := fun g hg => congrArg Subtype.val (h g hg)
    obtain ⟨x,hx⟩ := (invariantEquiv R H J).surjective ⟨y,hh⟩
    have e : restrictRows R H J x = y := congrArg Subtype.val hx
    refine ⟨⟨x,?_⟩,Subtype.ext (Subtype.ext e)⟩
    apply LinearMap.mem_ker.mpr
    apply restrict_inj R H K
    rw [restrict_cob,e,LinearMap.mem_ker.mp hy,map_zero]

def coverEquiv : W.cohomology H ≃ₗ[R] W.deck.downstairs H :=
  Submodule.Quotient.equiv _ _ (W.cocycleCover H) (by
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨invariantEquiv R H I a,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨x,hx⟩ := (invariantEquiv R H I).surjective a
      subst a
      exact ⟨_,⟨x,rfl⟩,rfl⟩)

end Window
end NonNormalTower.Cells
