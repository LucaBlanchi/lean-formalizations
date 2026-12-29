module

public import Proofs.Classification
public import Mathlib.GroupTheory.PushoutI

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid

variable {A B C D : Type} [Group A] [Group B] [Group C] [Group D]

def PairType (A B : Type) : Bool → Type
  | false => A
  | true => B

instance (i : Bool) : Group (PairType A B i) := by cases i; exact ‹Group A›; exact ‹Group B›

def diagram (f : C →* A) (g : C →* B) (i : Bool) : C →* PairType A B i := by
  cases i; exact f; exact g

theorem diagram_inj {f : C →* A} {g : C →* B} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∀ i, Function.Injective (diagram f g i) := by
  intro i; cases i; exact hf; exact hg

abbrev Glue (f : C →* A) (g : C →* B) := PushoutI (diagram f g)

namespace Glue

variable (f : C →* A) (g : C →* B)

abbrev left : A →* Glue f g := PushoutI.of (φ:=diagram f g) false
abbrev right : B →* Glue f g := PushoutI.of (φ:=diagram f g) true

theorem identify (x : C) : left f g (f x) = right f g (g x) :=
  (PushoutI.of_apply_eq_base (diagram f g) false x).trans
    (PushoutI.of_apply_eq_base (diagram f g) true x).symm

lemma ext {φ ψ : Glue f g →* D} (h : φ.comp (left f g) = ψ.comp (left f g))
    (h' : φ.comp (right f g) = ψ.comp (right f g)) : φ = ψ := by
  apply PushoutI.hom_ext_nonempty
  intro i; cases i; exact h; exact h'

def collapse : Coprod A B →* Glue f g := Coprod.lift (left f g) (right f g)

lemma onto : Function.Surjective (collapse f g) := by
  intro x
  induction x using PushoutI.induction_on with
  | of i t =>
    cases i
    · exact ⟨Coprod.inl t,rfl⟩
    · exact ⟨Coprod.inr t,rfl⟩
  | base c => exact ⟨Coprod.inl (f c),PushoutI.of_apply_eq_base (diagram f g) false c⟩
  | mul x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u*v,map_mul _ _ _⟩

def rel (c : C) : Coprod A B := Coprod.inl (f c) * (Coprod.inr (g c))⁻¹

def legs (p : A →* D) (q : B →* D) (i : Bool) : PairType A B i →* D := by
  cases i; exact p; exact q

def lift (p : A →* D) (q : B →* D) (h : p.comp f = q.comp g) : Glue f g →* D :=
  PushoutI.lift (legs p q) (p.comp f) (by intro i; cases i; rfl; exact h.symm)

lemma rel_kernel {S : Set C} (hs : Subgroup.closure S = ⊤) :
    Subgroup.normalClosure (rel f g '' S) = (collapse f g).ker := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨c,hc,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker]
    simp [collapse,rel,identify]
  let K := Subgroup.normalClosure (rel f g '' S)
  let p := QuotientGroup.mk' K
  let a := p.comp Coprod.inl
  let b := p.comp Coprod.inr
  have he : a.comp f = b.comp g := by
    apply MonoidHom.eq_of_eqOn_dense hs
    intro c hc
    have hh : p (rel f g c) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨c,hc,rfl⟩)
    rw [rel,map_mul,map_inv,mul_inv_eq_one] at hh
    exact hh
  have eq : (lift f g a b he).comp (collapse f g) = p := by
    apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro t
    · exact PushoutI.lift_of (φ:=diagram f g) (legs a b) (a.comp f) (by intro i; cases i; rfl; exact he.symm) (i:=false) t
    · exact PushoutI.lift_of (φ:=diagram f g) (legs a b) (a.comp f) (by intro i; cases i; rfl; exact he.symm) (i:=true) t
  intro x hx
  have hh : collapse f g x = 1 := hx
  apply (QuotientGroup.eq_one_iff (N:=K) _).mp
  change p x = 1
  rw [← eq,MonoidHom.comp_apply,hh,map_one]

instance fp [Group.IsFinitelyPresented A] [Group.IsFinitelyPresented B] [Group.FG C] :
    Group.IsFinitelyPresented (Glue f g) := by
  obtain ⟨S,hS,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG C)
  exact Group.IsFinitelyPresented.of_surjective _ (onto f g)
    ⟨_,hs.image _,rel_kernel f g hS⟩

end Glue

end ProfiniteFibres
