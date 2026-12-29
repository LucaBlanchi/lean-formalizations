module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Finiteness

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid

abbrev Double (R : Type) [Group R] := Coprod R R

variable {R S D : Type} [Group R] [Group S] [Group D]

def twistHom (a : R) : Double R →* Double R :=
  Coprod.lift Coprod.inl ((MulAut.conj (Coprod.inl a)).toMonoidHom.comp Coprod.inr)

@[simp] lemma twist_l (a x : R) : twistHom a (Coprod.inl x) = Coprod.inl x := by
  rw [twistHom,Coprod.lift_apply_inl]

@[simp] lemma twist_r (a x : R) :
    twistHom a (Coprod.inr x) = Coprod.inl a * Coprod.inr x * (Coprod.inl a)⁻¹ := by
  rw [twistHom,Coprod.lift_apply_inr]
  rfl

lemma twice (a : R) :
    (twistHom a⁻¹).comp (twistHom a) = MonoidHom.id _ := by
  apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro t <;> simp [mul_assoc]

def twist (a : R) : Double R ≃* Double R :=
  MonoidHom.toMulEquiv (twistHom a) (twistHom a⁻¹) (twice a) (by simpa using twice a⁻¹)

@[simp] lemma twist_apply (a : R) (x : Double R) : twist a x = twistHom a x := rfl

def diagonal (f : R →* S) : Double R →* Double S := Coprod.map f f

lemma diagonal_onto (f : R →* S) (hf : Function.Surjective f) :
    Function.Surjective (diagonal f) := by
  intro x
  induction x using Coprod.induction_on with
  | inl a => obtain ⟨t,rfl⟩ := hf a; exact ⟨Coprod.inl t,rfl⟩
  | inr a => obtain ⟨t,rfl⟩ := hf a; exact ⟨Coprod.inr t,rfl⟩
  | mul a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x*y,map_mul _ _ _⟩

end ProfiniteFibres
