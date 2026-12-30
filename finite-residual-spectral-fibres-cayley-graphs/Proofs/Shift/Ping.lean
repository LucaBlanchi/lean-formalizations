module
public import Proofs.Shift.Comparison
public import Mathlib.Algebra.Group.End
@[expose] public noncomputable section
namespace FiniteResidual.Shift.Ping
-- Signed cones as in p-adic-betti-numbers/Proofs/{Cone,Ping}.lean.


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



open FreeGroup (of mk)
variable {m : ℤ} {G : Type} [Group G]

def letter (b s : Bool) : FreeGroup Bool := if s then of b else (of b)⁻¹

variable (f : FreeGroup Bool →* G) (v : G → Bool → ℤ)
    (hm : 3 ≤ m) (hv : ∀ b, v 1 b = 1)
    (hh : ∀ b s g, v (f (letter b s)*g) b = v g b + m*signed s (v g (!b)))
    (hw : ∀ b s g, v (f (letter b s)*g) (!b) = v g (!b))

include hm hv hh hw

lemma cone_word {b s : Bool} (l : List (Bool × Bool))
    (h : FreeGroup.IsReduced ((b,s)::l)) :
    strong s (v (f (mk ((b,s)::l))) b) (v (f (mk ((b,s)::l))) (!b)) := by
  induction l generalizing b s with
  | nil =>
    rw [show mk [(b,s)] = letter b s by cases s <;> rfl,← mul_one (f _),hh,hw,hv,hv]
    exact fresh hm s
  | cons a l ih =>
    obtain ⟨c,t⟩ := a
    obtain ⟨he,h'⟩ := FreeGroup.isReduced_cons_cons.mp h
    have H := ih h'
    rw [show mk ((b,s)::(c,t)::l) = letter b s * mk ((c,t)::l) by cases s <;> rfl,
      map_mul,hh,hw]
    by_cases hbc : b=c
    · have hst : s=t := he hbc
      subst c; subst t
      exact again hm s H
    · have hc : c=(!b) := by cases b <;> cases c <;> simp_all
      subst c
      simp only [Bool.not_not] at H
      exact switch hm s t H

end FiniteResidual.Shift.Ping
