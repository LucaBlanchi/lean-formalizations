module

public import Proofs.Gains.Carry
public import Proofs.Gains.Long
public import Proofs.Gains.Splice
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-! Separated binary positions. Only labels with at most three positions
are needed for the local exchanges, but every endpoint bit has a label. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

abbrev Coord := ℕ × Fin 4
abbrev Label := Finset Coord

def axes (I : Finset ℕ) := I ×ˢ (univ : Finset (Fin 4))
def bit (A : Label) (u : Coord) : ℤ := if u ∈ A then 1 else 0
def total (P : Coord → ℕ) (A : Label) := ∑ u ∈ A, P u

def Adj (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
  (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

def Compatible (u v : Coord) := u.1 ≠ v.1 ∨ Adj u.2 v.2

def radius (s : ℕ) := 2^(6*s)+100*(s+1)

structure Board where
  I : Finset ℕ
  actors : Label
  incl : axes I ⊆ actors
  R : ℕ
  P : Coord → ℕ
  M : ℕ
  m : ℕ
  n : ℕ
  s : ℕ
  labels : Finset Label
  bonus : Label → ℕ
  positive : 0 < M
  size : I.card ≤ s
  bounds : ∀ u ∈ actors, M ≤ P u ∧ P u ≤ R*M
  inside : ∀ A ∈ labels, A ⊆ actors
  zero : ∅ ∈ labels
  single : ∀ u ∈ actors, {u} ∈ labels
  pair : ∀ u ∈ actors, ∀ v ∈ actors, Compatible u v → {u,v} ∈ labels
  triple : ∀ u ∈ actors, ∀ v ∈ actors, ∀ w ∈ actors,
    u.1 ≠ v.1 → v.1 ≠ w.1 → u.1 ≠ w.1 → {u,v,w} ∈ labels
  valid : ∀ A ∈ labels, ∀ u ∈ A, ∀ v ∈ A, u ≠ v → Compatible u v
  base : bonus ∅ = 0
  unit : ∀ u ∈ actors, bonus {u} = 0
  link : ∀ u ∈ actors, ∀ v ∈ actors, u.1 = v.1 → Adj u.2 v.2 → bonus {u,v} = 1
  bound : ∀ A ∈ labels, bonus A ≤ s
  fits : ∀ A ∈ labels, total P A ≤ m + bonus A
  expansion : n = ∑ A ∈ labels, 2^(m + bonus A - total P A)
  sep : ∀ A ∈ labels, ∀ D ∈ labels, ∀ C ∈ labels, ∀ E ∈ labels,
    total P A + total P D ≤ total P C + total P E + 4*radius s →
    total P C + total P E ≤ total P A + total P D + 4*radius s →
    ∀ u, bit A u + bit D u = bit C u + bit E u

variable {A D C E : Label} {I : Finset ℕ} {u v : Coord}

@[simp] lemma mem_axes : u ∈ axes I ↔ u.1 ∈ I := by simp [axes]
@[simp] lemma card_axes (I : Finset ℕ) : (axes I).card = 4*I.card := by
  simp [axes,mul_comm]

@[simp] lemma bit_empty (u : Coord) : bit ∅ u = 0 := by simp [bit]
@[simp] lemma bit_one : bit A u = 1 ↔ u ∈ A := by simp [bit]
@[simp] lemma bit_zero : bit A u = 0 ↔ u ∉ A := by simp [bit]
lemma bit_mem (h : u ∈ A) : bit A u = 1 := bit_one.mpr h
lemma bit_not (h : u ∉ A) : bit A u = 0 := bit_zero.mpr h
lemma bit_bounds (A : Label) (u : Coord) : 0 ≤ bit A u ∧ bit A u ≤ 1 := by
  unfold bit;split <;> omega
lemma bit_ext (h : ∀ u, bit A u = bit D u) : A = D := by
  ext u;rw [←bit_one,h,bit_one]

@[simp] lemma total_empty (P : Coord → ℕ) : total P ∅ = 0 := by simp [total]
@[simp] lemma total_single (P : Coord → ℕ) (u : Coord) : total P {u} = P u := by simp [total]

lemma total_pair (P : Coord → ℕ) (h : u ≠ v) : total P {u,v} = P u + P v := by
  simp [total,h]

namespace Board
variable (b : Board)

lemma num_actors : 4*b.I.card ≤ b.actors.card := by
  rw [←card_axes];exact card_le_card b.incl

abbrev weight := total b.P
def place (A : Label) := b.m+b.bonus A-b.weight A

lemma eq (a : A ∈ b.labels) (d : D ∈ b.labels)
    (l : b.weight A ≤ b.weight D + 4*radius b.s)
    (r : b.weight D ≤ b.weight A + 4*radius b.s) : A = D := by
  apply bit_ext
  intro u
  simpa using b.sep A a ∅ b.zero D d ∅ b.zero (by simpa using l) (by simpa using r) u

lemma injective : Set.InjOn b.place b.labels := by
  intro A a D d h
  have f : b.place A + b.weight A = b.m+b.bonus A := Nat.sub_add_cancel (b.fits A a)
  have g : b.place D + b.weight D = b.m+b.bonus D := Nat.sub_add_cancel (b.fits D d)
  have t := b.bound A a
  have u := b.bound D d
  rw [h] at f
  have large : b.s ≤ 4*radius b.s := by unfold radius;linarith [Nat.zero_le (2^(6*b.s))]
  apply b.eq a d <;> linarith only [f,g,t,u,large,Nat.zero_le (b.bonus A),Nat.zero_le (b.bonus D)]

lemma leading : 2^b.m ≤ b.n := by
  rw [b.expansion]
  have h := single_le_sum (f:=fun A => 2^(b.m+b.bonus A-b.weight A)) (fun _ _ => Nat.zero_le _) b.zero
  simpa only [b.base,weight,total_empty,add_zero,Nat.sub_zero] using h

lemma card_bound (a : A ∈ b.labels) {k : ℕ} (u : b.weight A ≤ k*b.M) : A.card ≤ k := by
  apply le_of_mul_le_mul_right _ b.positive
  refine le_trans ?_ u
  simpa [weight,total] using sum_le_sum (s:=A) (f:=fun _ => b.M) (g:=b.P)
    (fun x hx => (b.bounds x (b.inside _ a hx)).1)

end Board
end ChainLengths.Gains
