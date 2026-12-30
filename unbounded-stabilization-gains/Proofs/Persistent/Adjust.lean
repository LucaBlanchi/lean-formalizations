module

public import Proofs.Persistent.Padded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Slice independent coordinate changes, with one compensating
coordinate to keep the length of the binary expansion fixed. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {U T : Label} {w r L k s : ℕ} {u z : Coord} {v V P Q : Coord → ℕ}

abbrev Choices (U : Label) (z : Coord) (L : ℕ) := ↥(U.erase z) → Fin L

def move (f : Choices U z L) (u : Coord) : ℕ :=
  if h : u ∈ U.erase z then (f ⟨u,h⟩).val else 0

def adjust (v : Coord → ℕ) (T : Label) (w r : ℕ) (f : Choices U z L) (u : Coord) :=
  w*v u - move f u + if u=z then total (move f) T + r else 0

structure Slice (U T : Label) (z : Coord) (v : Coord → ℕ) (w r L : ℕ) : Prop where
  inside : T ⊆ U
  pivot : z ∈ T
  pos : ∀ u ∈ U, 0 < v u
  room : 20*(U.card*L+r) ≤ w

def Near (P v : Coord → ℕ) (U : Label) (w : ℕ) :=
  ∀ A ⊆ U, total P A ≤ w*total v A + w/20 ∧ w*total v A ≤ total P A + w/20

namespace Slice
variable (h : Slice U T z v w r L)
include h

lemma size (f : Choices U z L) {A : Label} (a : A ⊆ U) : total (move f) A + r ≤ w/20 := by
  have t : total (move f) A ≤ U.card*L := by
    refine le_trans (total_le _ a) ?_
    rw [←smul_eq_mul,←sum_const,total]
    apply sum_le_sum
    intro u hu
    unfold move;split <;> omega
  have := h.room
  omega

lemma eq (f : Choices U z L) (u : Coord) (hu : u ∈ U) :
    adjust v T w r f u + move f u =
    w*v u + if u=z then total (move f) T + r else 0 := by
  have t := h.size f (singleton_subset_iff.mpr hu)
  rw [total_single] at t
  have p := Nat.le_mul_of_pos_right w (h.pos _ hu)
  unfold adjust;omega

lemma sum_eq (f : Choices U z L) {A : Label} (a : A ⊆ U) :
    total (adjust v T w r f) A + total (move f) A =
      w*total v A + if z ∈ A then total (move f) T + r else 0 := by
  rw [total,total,←sum_add_distrib]
  rw [sum_congr rfl fun u hu => h.eq f u (a hu),sum_add_distrib,←mul_sum]
  simp [total]

lemma top_eq (f : Choices U z L) :
    total (adjust v T w r f) T = w*total v T + r := by
  have := h.sum_eq f h.inside
  rw [ite_eq_left h.pivot] at this
  omega

lemma near (f : Choices U z L) : Near (adjust v T w r f) v U w := by
  intro A a
  have := h.size f a
  have := h.size f h.inside
  have e := h.sum_eq f a
  split at e <;> omega

lemma unique {f g : Choices U z L} (e : ∀ u ∈ U, adjust v T w r f u = adjust v T w r g u) :
    f = g := by
  funext u
  have m := mem_erase.mp u.property
  have a := h.eq f _ m.2
  have b := h.eq g _ m.2
  rw [e _ m.2,ite_eq_right m.1] at a
  rw [ite_eq_right m.1] at b
  have tt : move f u.val = move g u.val := by omega
  apply Fin.ext
  simpa only [move,dite_eq_left u.property] using tt

end Slice

lemma close_multiple {a b : ℕ} (p : 0 < w)
    (l : w*a ≤ w*b + w/2) (t : w*b ≤ w*a + w/2) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this;omega
  · exact h
  have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this;omega

lemma Near.spread (h : Near P (packed V k) U w)
    (incl : U ⊆ axes (range k)) (room : 20*radius s+1 ≤ w) : Spread P U (4*radius s) := by
  intro A a B b C c D d l t
  have p : w*(total (packed V k) A+total (packed V k) B) =
      w*(total (packed V k) C+total (packed V k) D) := by
    have := h _ a
    have := h _ b
    have := h _ c
    have := h _ d
    congr 1
    apply close_multiple (w:=w) (by omega) <;> rw [mul_add,mul_add] <;> omega
  have aux (H : Label) : total (fun u => w*packed V k u) H = w*total (packed V k) H :=
    (mul_sum H _ _).symm
  apply separated (Subset.refl (range k)) (s:=s) (K:=w) (by omega) V
    A (a.trans incl) B (b.trans incl) C (c.trans incl) D (d.trans incl) <;>
    rw [aux,aux,aux,aux,←mul_add,←mul_add,p] <;> omega

end ChainLengths.Gains
