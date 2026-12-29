module
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
@[expose] public section
noncomputable section
namespace Cheeger.Speed
open FreeGroup (of lift lift_apply_of)

abbrev F := FreeGroup Bool
abbrev C := ZMod 5
abbrev I := Option C
abbrev B := FreeGroup I
def x : F := of false
def y : F := of true
def jump (b : Bool) : C := if b then 2 else 1
def π : F →* Multiplicative C := lift fun b => Multiplicative.ofAdd (jump b)

def letter (b : Bool) (k : C) : B :=
  if b then of (some k) else if k = 4 then of none else 1

def step (b : Bool) : Equiv.Perm (C × B) where
  toFun p := (p.1 + jump b, letter b p.1 * p.2)
  invFun p := (p.1 - jump b, (letter b (p.1 - jump b))⁻¹ * p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def act : F →* Equiv.Perm (C × B) := lift step

def rep (k : C) : F := x ^ k.val
def basis : I → F
  | none => x^5
  | some k => (rep (k+2))⁻¹ * y * rep k

def embed : B →* F := lift basis
def readState (p : C × B) : F := rep p.1 * embed p.2

theorem fundamental (b : Bool) (k : C) :
    rep (k + jump b) * embed (letter b k) = of b * rep k := by
  cases b
  · have l : ∀ i : C, i ≠ 4 → (i+1).val = 1 + i.val := by decide
    by_cases h : k = 4
    · subst k; simp [rep, letter, jump, embed, basis,x,show (4 : C) + 1 = 0 by decide,show (4 : C).val = 4 by decide]; group
    simp [rep,letter,h,jump,l _ h,pow_add,x]
  · simp [letter,jump,embed,basis,y,mul_assoc]

theorem transitions (w : F) (p : C × B) :
    readState (act w p) = w * readState p ∧ (act w p).1 = p.1 + (π w).toAdd := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => simp
  | of b =>
    simp only [act,π,lift_apply_of,readState,step,Equiv.coe_fn_mk,map_mul,
      ← mul_assoc,fundamental]; exact ⟨trivial,rfl⟩
  | inv_of b ih =>
    obtain ⟨h,e⟩ := ih (act (of b)⁻¹ p)
    rw [map_inv,← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at h e
    rw [map_inv,map_inv]
    change _ ∧ _ = p.1 + -(π (of b)).toAdd
    rw [← sub_eq_add_neg]
    exact ⟨(eq_inv_mul_iff_mul_eq.mpr h.symm), (eq_sub_iff_add_eq.mpr e.symm)⟩
  | mul u v hi hj =>
    rw [map_mul,Equiv.Perm.mul_apply,map_mul,(hi _).1,(hi _).2,(hj _).1,(hj _).2,mul_assoc,add_assoc,add_comm (π v).toAdd]
    exact ⟨rfl,rfl⟩

end Cheeger.Speed
