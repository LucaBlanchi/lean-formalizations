module

public import Proofs.PlaneLeft
public import Proofs.Reverse
public import Proofs.Coinduce

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

/-- Common model for the two actions in (2) and (3). -/
structure Pencil (p : ℕ) [Fact p.Prime] (K D : Type) [Field K] [Algebra (ZMod p) K]
    [Group D] where
  V : Type
  [add : AddCommGroup V]
  [fin : Finite V]
  top : V →+ K
  soc : K →+ V
  onto : Function.Surjective top
  inj : Function.Injective soc
  exactness : ∀ x, top x = 0 ↔ ∃ z, soc z = x
  lift : ∀ S : K ≃ₗ[ZMod p] K, ∃ t : V ≃+ V,
    (∀ x, top (t x) = S (top x)) ∧ ∀ z, t (soc z) = soc (S z)
  lin : K → D → K
  mul : ∀ a g h, lin a (g*h) = lin a g + lin a h
  faithful : ∀ a, Full p a → ∀ g, lin a g = 0 → g = 1
  axis : ∃ g, ∀ a, lin a g = a
  fixed : (∃ g, ∀ a, lin a g = 1) ∨ ∀ x, p • x = soc (top x)
  split : ∀ g, ∃ c d : ZMod p, ∀ a, lin a g = c • (1 : K) + d • a

attribute [instance] Pencil.add Pencil.fin

namespace Pencil
variable (A : Pencil p K D)

def plane (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] [Finite K] :
    Pencil p K (Planes.D p) where
  V := K × K
  top := AddMonoidHom.fst _ _
  soc := AddMonoidHom.inr _ _
  onto x := ⟨(x,0),rfl⟩
  inj := fun _ _ h => congrArg Prod.snd h
  exactness x := ⟨fun h => ⟨x.2,Prod.ext h.symm rfl⟩,by rintro ⟨z,rfl⟩; rfl⟩
  lift S := ⟨S.toAddEquiv.prodCongr S.toAddEquiv,fun _ => rfl,
    fun _ => Prod.ext S.map_zero rfl⟩
  lin := Planes.lin
  mul := Planes.lin_mul
  faithful _ ha g := (Planes.lin_zero ha g).mp
  axis := ⟨Planes.j p,fun _ => Planes.lin_j⟩
  fixed := .inl ⟨Planes.i p,fun _ => Planes.lin_i⟩
  split g := ⟨g.toAdd.1,g.toAdd.2,fun _ => rfl⟩

def cyclic (C : Frame p K) : Pencil p K (Multiplicative (ZMod p)) where
  V := C.V
  top := C.top
  soc := C.soc
  onto := C.onto
  inj := C.inj
  exactness := C.exactness
  lift := C.lift_equiv
  lin a g := g.toAdd • a
  mul _ g h := add_smul g.toAdd h.toAdd _
  faithful a ha g h := Multiplicative.toAdd.injective
    ((smul_eq_zero.mp h).resolve_right ha.ne_zero)
  axis := ⟨Multiplicative.ofAdd 1,fun _ => one_smul _ _⟩
  fixed := .inr C.times
  split g := ⟨0,g.toAdd,by simp⟩

lemma ts (x : K) : A.top (A.soc x) = 0 := (A.exactness _).mpr ⟨x,rfl⟩

lemma one (a : K) : A.lin a 1 = 0 :=
  add_left_cancel ((A.mul a 1 1).symm.trans (by rw [one_mul,add_zero]))

def shear (a : K) (q : D) (x : A.V) := x + A.soc (A.lin a q * A.top x)

def action (a : K) : Act D :=
  Act.create (Multiplicative A.V)
    (fun q x => Multiplicative.ofAdd (A.shear a q x.toAdd))
    (fun x => by
      change A.shear a 1 x.toAdd = x.toAdd
      simp [shear,A.one])
    (fun q r x => by
      change A.shear a (q*r) x.toAdd = A.shear a q (A.shear a r x.toAdd)
      simp only [shear,map_add,A.ts,add_zero,A.mul,add_mul]; ac_rfl)
    (fun q x y => by
      change A.shear a q (x.toAdd+y.toAdd) = A.shear a q x.toAdd + A.shear a q y.toAdd
      simp only [shear,map_add,mul_add]; ac_rfl)

lemma card : Nat.card A.V = Nat.card K * Nat.card K := by
  obtain ⟨f,hf⟩ := Function.surjective_iff_hasRightInverse.mp A.onto
  let g (x : K × K) := f x.1 + A.soc x.2
  have ht (x : K × K) : A.top (g x) = x.1 := by unfold g; rw [map_add,A.ts,hf _,add_zero]
  have hi : Function.Injective g := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    have hu : x = u := (ht _).symm.trans ((congrArg A.top he).trans (ht _))
    subst u
    exact Prod.ext rfl (A.inj (add_left_cancel he))
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨z,hz⟩ := (A.exactness (x - f (A.top x))).mp (by rw [map_sub,hf _,sub_self])
    exact ⟨(A.top x,z),by change f _ + A.soc z = x; rw [hz,add_sub_cancel]⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨hi,hs⟩)).symm.trans (Nat.card_prod _ _)

end Pencil

end TwoProfiles.Families
