module

public import AiMath.LittlewoodInactiveCoefficients

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- A pointwise two-set cover gives the corresponding bound for counts,
with multiplicities retained when the list is not injective. -/
lemma filter_length_le_cover {α : Type*} (xs : List α) (p q r : α → Bool)
    (h : ∀ x ∈ xs, p x=true → q x=true ∨ r x=true) :
    (xs.filter p).length≤(xs.filter q).length+(xs.filter r).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp_all <;> omega

/-- Among the exposed index pairs, a nonzero difference at either end can
occur only at an active index or an exceptional one. -/
theorem CompatibleProducts.defect_pairs_count {d e : ℕ}
    {a U : Fin d → Bool} {b V : Fin e → Bool}
    {N : ℕ} {T : Finset ℕ} {rpl rph rql rqh : ℕ → ZMod 8}
    (c : CompatibleProducts a U b V N T rpl rph rql rqh)
    (js : List (SmallRevealIndex e)) (hw : ∀ j ∈ js, j.val≤N) :
    (js.filter (fun j => (c.ql-c.ph).coeff j.val≠0 ∨ (c.qh-c.pl).coeff j.val≠0)).length ≤
      smallTargetActiveCount (endLift a U false) (endLift a U true) b V T js +
        (js.filter (fun j => j.val∈T)).length := by
  apply filter_length_le_cover
  intro j hj hcoeff
  by_cases hjT : j.val∈T
  · exact Or.inr (by simpa using hjT)
  · cases hactive : smallTargetActive (endLift a U false) (endLift a U true) b V T j.val with
    | true => exact Or.inl rfl
    | false =>
      obtain ⟨hl,hh⟩ := c.inactive_defects j.val (hw j hj) hjT hactive
      have hn : (c.ql-c.ph).coeff j.val≠0 ∨ (c.qh-c.pl).coeff j.val≠0 :=
        of_decide_eq_true hcoeff
      rcases hn with h | h
      · exact (h hl).elim
      · exact (h hh).elim

#print axioms CompatibleProducts.defect_pairs_count
end AiMath.Littlewood
