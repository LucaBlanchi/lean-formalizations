module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Bool.Basic

@[expose] public section

namespace PadicBetti.Power

def leads (x y : ℤ) := (0<y ∧ y<x) ∨ (y<0 ∧ x<y)
def signed (s : Bool) (x : ℤ) := if s then x else -x

def strong (s : Bool) (x y : ℤ) := leads x (signed s y)

lemma stiff {m : ℤ} (hm : 3 ≤ m) {x y : ℤ} (h : 0 < y ∨ y < 0)
    (hx : (0<y → -y ≤ x) ∧ (y<0 → x ≤ -y)) :
    leads (x+m*y) y := by
  rcases h with h|h
  · exact Or.inl ⟨h,by nlinarith [hx.1 h]⟩
  · exact Or.inr ⟨h,by nlinarith [hx.2 h]⟩

lemma fresh {m : ℤ} (hm : 3 ≤ m) (s : Bool) :
    strong s (1+m*signed s 1) 1 := by
  apply stiff hm <;> cases s <;> simp [signed]

lemma again {m : ℤ} (hm : 3 ≤ m) (s : Bool) {x y : ℤ} (h : strong s x y) :
    strong s (x+m*signed s y) y := by
  apply stiff hm <;> unfold strong leads at h <;> omega

lemma switch {m : ℤ} (hm : 3 ≤ m) (s t : Bool) {x y : ℤ} (h : strong t y x) :
    strong s (x+m*signed s y) y := by
  apply stiff hm <;> cases s <;> cases t <;> simp [strong,leads,signed] at * <;> omega

lemma unbalanced (s : Bool) : ¬ strong s 1 1 := by cases s <;> simp [strong,leads,signed]

end PadicBetti.Power
