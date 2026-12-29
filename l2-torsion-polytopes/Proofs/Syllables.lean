module

public import Proofs.Relator
public import Mathlib.Data.List.Rotate

@[expose] public noncomputable section

namespace FoxPolytopes

open Monoid List

abbrev Syll (A : Type) := A ⊕ Cyclic

variable {A : Type} [Group A]

def invert : Syll A → Syll A := Sum.map (·⁻¹) (·⁻¹)
def dual (w : List (Syll A)) := w.reverse.map invert

def embed : Syll A → Free A := Sum.elim Coprod.inl Coprod.inr
def read (w : List (Syll A)) : Free A := (w.map embed).prod

def mark {B : Type} : Syll B → List B := Sum.elim (fun x => [x]) (fun _ => [])
def marks {B : Type} (w : List (Syll B)) := w.flatMap mark

def trail (a z : A) (s : Bool) : List (A × Bool) → List (Syll A)
  | [] => [.inr (Multiplicative.ofAdd (sign s)),.inl (a⁻¹*z)]
  | (x,t)::l =>
    .inr (Multiplicative.ofAdd (sign s)) :: .inl (a⁻¹*x) :: trail x z t l

def cycle : List (A × Bool) → List (Syll A)
  | [] => []
  | (a,s)::l => trail a a s l

lemma read_trail (a z : A) (s : Bool) (l : List (A × Bool)) :
    read (trail a z s l) = y A ^ sign s * (Coprod.inl a)⁻¹ * relator l * Coprod.inl z := by
  have he (t : Bool) : (Coprod.inr (Multiplicative.ofAdd (sign t)) : Free A) = y A ^ sign t := by
    cases t <;> simp [y,sign,← map_inv]
  induction l generalizing a s with
  | nil => simp [read,trail,embed,he,mul_assoc]
  | cons p l ih =>
    obtain ⟨x,t⟩ := p
    change Coprod.inr (Multiplicative.ofAdd (sign s)) *
      (Coprod.inl (a⁻¹*x) * read (trail x z t l)) = _
    rw [ih,he]
    simp [factor,mul_assoc]

lemma conjugate {l : List (A × Bool)} (hl : l ≠ []) :
    ∃ a : A, read (cycle l) = (Coprod.inl a)⁻¹ * relator l * Coprod.inl a := by
  match l with
  | [] => contradiction
  | (a,s)::l =>
    refine ⟨a,?_⟩
    simp [cycle,read_trail,factor,mul_assoc]

lemma marks_trail (a z : A) (s : Bool) (l : List (A × Bool)) :
    marks (trail a z s l) = tailGaps a z l := by
  induction l generalizing a s with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x,t⟩ := p
    exact congrArg ((a⁻¹*x)::·) (ih x t)

lemma marks_cycle (l : List (A × Bool)) : marks (cycle l) = gaps l := by
  cases l with
  | nil => rfl
  | cons p l => exact marks_trail _ _ _ _

def color {B : Type} : Syll B → Bool := Sum.elim (fun _ => true) (fun _ => false)

def pattern (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b :: (!b) :: pattern b n

lemma colors_trail (a z : A) (s : Bool) (l : List (A × Bool)) :
    (trail a z s l).map color = pattern false (l.length+1) := by
  induction l generalizing a s with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x,t⟩ := p
    exact congrArg (fun w => false::true::w) (ih x t)

lemma colors_cycle (l : List (A × Bool)) :
    (cycle l).map color = pattern false l.length := by
  cases l with
  | nil => rfl
  | cons p l => exact colors_trail _ _ _ _

lemma cycles_length (l : List (A × Bool)) : (cycle l).length = 2*l.length := by
  have he (n : ℕ) : (pattern false n).length = 2*n := by
    induction n <;> simp [pattern, *]; omega
  simpa [he] using congrArg List.length (colors_cycle l)

end FoxPolytopes
