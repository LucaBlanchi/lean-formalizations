module

public import Proofs.Cone
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public noncomputable section

namespace PadicBetti.Power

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

lemma ping : Function.Injective f := by
  intro x y he
  suffices hh₀ : x*y⁻¹=1 from mul_inv_eq_one.mp hh₀
  have ee : f (x*y⁻¹)=1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  have hw' : FreeGroup.IsReduced (x*y⁻¹).toWord := FreeGroup.isReduced_toWord
  have eq : mk (x*y⁻¹).toWord = x*y⁻¹ := FreeGroup.mk_toWord
  cases h : (x*y⁻¹).toWord with
  | nil => rw [h] at eq; exact eq.symm
  | cons a l =>
    obtain ⟨b,s⟩ := a
    rw [h] at hw' eq
    have hh' := cone_word f v hm hv hh hw l hw'
    rw [eq,ee,hv,hv] at hh'
    exact (unbalanced _ hh').elim

end PadicBetti.Power
