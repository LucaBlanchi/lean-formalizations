module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace JSJLocal

open Monoid Equiv Set

abbrev Free (A : Type) [Group A] := Coprod A (Multiplicative ℤ)

variable {A : Type} [Group A]

abbrev shift (A : Type) [Group A] (n : ℤ) : Free A := Coprod.inr (Multiplicative.ofAdd n)

theorem shift_add (i j : ℤ) : shift A (i+j) = shift A i * shift A j :=
  map_mul Coprod.inr _ _

theorem shift_zero : shift A 0 = 1 := map_one Coprod.inr

theorem shift_neg (i : ℤ) : shift A (-i) = (shift A i)⁻¹ :=
  map_inv Coprod.inr _

/-- Only finitely many local action formulas are needed to follow a word. -/
def Follows (g : Free A) : Prop :=
  ∃ S : Set (Free A), S.Finite ∧
   ∀ (T : Type) (ρ : Free A →* Perm T) (φ : Free A → T),
    (∀ a x, x ∈ S → ρ (Coprod.inl a) (φ x) = φ (Coprod.inl a * x)) →
    (∀ x ∈ S, ρ (shift A 1) (φ x) = φ (shift A 1 * x)) →
    ρ g (φ 1) = φ g

variable {g : Free A}

theorem Follows.left (h : Follows g) (a : A) : Follows (Coprod.inl a * g) := by
  obtain ⟨S, f, u⟩ := h
  refine ⟨insert g S, f.insert _, fun T ρ φ ha ht => ?_⟩
  have H := u T ρ φ (fun i x hx => ha i x (mem_insert_of_mem _ hx))
    (fun x hx => ht x (mem_insert_of_mem _ hx))
  rw [map_mul, Perm.mul_apply, H, ha a g (mem_insert _ _)]

theorem Follows.up (h : Follows g) : Follows (shift A 1 * g) := by
  obtain ⟨S, f, u⟩ := h
  refine ⟨insert g S, f.insert _, fun T ρ φ ha ht => ?_⟩
  have H := u T ρ φ (fun i x hx => ha i x (mem_insert_of_mem _ hx))
    (fun x hx => ht x (mem_insert_of_mem _ hx))
  rw [map_mul, Perm.mul_apply, H, ht g (mem_insert _ _)]

theorem Follows.down (h : Follows g) : Follows (shift A (-1) * g) := by
  obtain ⟨S, f, u⟩ := h
  refine ⟨insert (shift A (-1) * g) S, f.insert _, fun T ρ φ ha ht => ?_⟩
  have H := u T ρ φ (fun i x hx => ha i x (mem_insert_of_mem _ hx))
    (fun x hx => ht x (mem_insert_of_mem _ hx))
  have J := ht _ (mem_insert _ _)
  rw [shift_neg, mul_inv_cancel_left] at J
  apply (ρ (shift A 1)).injective
  rw [shift_neg, J, ← Perm.mul_apply, ← map_mul, mul_inv_cancel_left, H]

theorem follows (g : Free A) : Follows g := by
  induction g using Coprod.induction_on' with
  | one => exact ⟨∅, finite_empty, fun _ _ _ _ _ => by simp⟩
  | inl_mul a _ h => exact h.left a
  | inr_mul z x h =>
    change Follows (shift A z.toAdd * x)
    generalize z.toAdd = n
    induction n using Int.inductionOn' (b := 0) with
    | zero => simpa [shift_zero] using h
    | succ i _ ih => rw [add_comm, shift_add, mul_assoc]; exact ih.up
    | pred i _ ih => rw [sub_eq_add_neg, add_comm, shift_add, mul_assoc]; exact ih.down

theorem finite_test [Finite A] (g : Free A) :
    ∃ S : Set (Free A), S.Finite ∧ 1 ∈ S ∧ g ∈ S ∧
      (∀ a x, x ∈ S → Coprod.inl a * x ∈ S) ∧
      ∀ (T : Type) (ρ : Free A →* Perm T) (φ : Free A → T),
        (∀ a x, x ∈ S → ρ (Coprod.inl a) (φ x) = φ (Coprod.inl a * x)) →
        (∀ x ∈ S, ρ (shift A 1) (φ x) = φ (shift A 1 * x)) →
        ρ g (φ 1) = φ g := by
  obtain ⟨S, f, H⟩ := follows g
  let U := insert 1 (insert g S)
  let W := image2 (fun (a : A) x => Coprod.inl a * x) univ U
  have sub : U ⊆ W := fun x hx => ⟨1, trivial, x, hx, by simp⟩
  refine ⟨W, (finite_univ (α := A)).image2 _ ((f.insert g).insert 1),
    sub (mem_insert _ _), sub (mem_insert_of_mem _ (mem_insert _ _)), ?_, ?_⟩
  · rintro a _ ⟨b, _, x, hx, rfl⟩
    exact ⟨a*b, trivial, x, hx, by simp only [map_mul, mul_assoc]⟩
  · intro T ρ φ ha ht
    have hu : S ⊆ W := (subset_insert _ _).trans ((subset_insert _ _).trans sub)
    exact H T ρ φ (fun a x hx => ha a x (hu hx)) (fun x hx => ht x (hu hx))

end JSJLocal
