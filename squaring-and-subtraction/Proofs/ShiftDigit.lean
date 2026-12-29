module

public import Proofs.Radix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Registers carrying two positive differences. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {x y a V n r k : ℕ} {S T : Set ℕ}


def Safe (V x : ℕ) (S : Set ℕ) := x∈S ∧ x-1∈S ∧ x-V∈S

theorem Safe.sub (h : Safe V x S) (ht : S ⊆ T) : Safe V x T :=
  ⟨ht h.1,ht h.2.1,ht h.2.2⟩

theorem twoTable (h0 : 0∈S) (h1 : 1∈S) (h2 : 2∈S) : Table 2 1 S := by
  refine ⟨h0,by simpa,?_⟩
  intro i hi d hd
  rw [show i=0 by omega,pow_zero,mul_one]
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> assumption

theorem add_binary (h : Bag r S) (ht : Table 2 1 S) (hn : n<2^k) :
    ∃ T,S ⊆ T ∧ Bag (r+k*3) T ∧ n∈T :=
  blocks h (by decide : 1 < 2) ht k (by simpa)

theorem one_less (h : Bag r S) (hx : Safe V x S) (hy : Safe V y S)
    (hu : 0<x) (hv : 0<y) (ha : a=x+y ∨ a=x*y) :
    ∃ T,S ⊆ T ∧ Bag (r+3) T ∧ a∈T ∧ a-1∈T := by
  have hh := h.new hx.1 hy.1 _ ha
  have h' := hh.new (Or.inr hx.2.1) (Or.inr hy.1) ((x-1)*y) (.inr rfl)
  let T := insert ((x-1)*y) (insert a S)
  have incl : S ⊆ T := fun _ hz => Or.inr (Or.inr hz)
  have mem : a∈T := Or.inr (Or.inl rfl)
  rcases ha with e|e
  · exact ⟨_,fun _ hz => .inr (incl hz),h'.new (incl hx.2.1) (incl hy.1)
      (a-1) (.inl (by omega)),.inr mem,.inl rfl⟩
  refine ⟨_,fun _ hz => .inr (incl hz),h'.new (Set.mem_insert _ _) (incl hy.2.1)
    (a-1) (.inl ?_),.inr mem,.inl rfl⟩
  rw [e,Nat.sub_mul,one_mul];have := Nat.le_mul_of_pos_left y hu;omega

theorem difference (h : Bag r S) (hx : Safe V x S) (hy : Safe V y S)
    (hV : V∈S) (hu : V≤x) (hv : 0<y) (ha : a=x+y ∨ a=x*y) :
    ∃ T,S ⊆ T ∧ Bag (r+3) T ∧ a-V∈T := by
  have hh := h.new hx.2.2 hy.1 ((x-V)*y) (.inr rfl)
  have h' := hh.new (.inr hV) (.inr hy.2.1) (V*(y-1)) (.inr rfl)
  let T := insert (V*(y-1)) (insert ((x-V)*y) S)
  have incl : S ⊆ T := fun _ hz => Or.inr (Or.inr hz)
  rcases ha with e|e
  · exact ⟨_,fun _ hz => .inr (incl hz),h'.new (incl hx.2.2) (incl hy.1)
      (a-V) (.inl (by omega)),.inl rfl⟩
  have hm : (x-V)*y ∈ T := .inr (.inl rfl)
  refine ⟨_,fun _ hz => .inr (incl hz),h'.new hm (Set.mem_insert _ _)
    (a-V) (.inl ?_),.inl rfl⟩
  rw [e,Nat.sub_mul,Nat.mul_sub,mul_one]
  have := Nat.mul_le_mul_right y hu
  have := Nat.le_mul_of_pos_right V hv;omega

end AMC.Simulation
