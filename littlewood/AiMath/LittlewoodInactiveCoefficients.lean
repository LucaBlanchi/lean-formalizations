module

public import AiMath.LittlewoodSmallTargetPaths
public import AiMath.LittlewoodCompatibleProducts

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Inactivity is equality of actual integer coefficients, not merely a
congruence, because every coefficient involved is a sign outside T. -/
theorem CompatibleProducts.inactive_coefficients {d e : ℕ}
    {a U : Fin d → Bool} {b V : Fin e → Bool}
    {N : ℕ} {T : Finset ℕ} {rpl rph rql rqh : ℕ → ZMod 8}
    (c : CompatibleProducts a U b V N T rpl rph rql rqh)
    (j : ℕ) (hjN : j≤N) (hjT : j∉T)
    (hn : ¬ ActiveResidues (smallTargetResidues (endLift a U false)
      (endLift a U true) b V j)) :
    c.pl.coeff j=c.qh.coeff j ∧ c.ph.coeff j=c.ql.coeff j := by
  have hs (p : ℤ[X]) (r : ℕ → ZMod 8)
      (hm : (p,r) ∈ [(c.pl,rpl),(c.ph,rph),(c.ql,rql),(c.qh,rqh)]) :
      p.coeff j=1 ∨ p.coeff j= -1 := (c.prescribed p r hm).2 j hjN hjT
  dsimp only [ActiveResidues, smallTargetResidues] at hn
  rw [← c.pl_map, ← c.qh_map, ← c.ph_map, ← c.ql_map] at hn
  simp only [coeff_map] at hn
  change ¬ (signOfFour (c.pl.coeff j : ZMod 4)≠signOfFour (c.qh.coeff j : ZMod 4) ∨
    signOfFour (c.ph.coeff j : ZMod 4)≠signOfFour (c.ql.coeff j : ZMod 4)) at hn
  rw [signOfFour_int_sign _ (hs c.pl rpl (by simp)),
    signOfFour_int_sign _ (hs c.ph rph (by simp)),
    signOfFour_int_sign _ (hs c.ql rql (by simp)),
    signOfFour_int_sign _ (hs c.qh rqh (by simp))] at hn
  simpa only [not_or, not_not] using hn

/-- Both ends of the difference vanish at a nonexceptional inactive step. -/
theorem CompatibleProducts.inactive_defects {d e : ℕ}
    {a U : Fin d → Bool} {b V : Fin e → Bool}
    {N : ℕ} {T : Finset ℕ} {rpl rph rql rqh : ℕ → ZMod 8}
    (c : CompatibleProducts a U b V N T rpl rph rql rqh)
    (j : ℕ) (hjN : j≤N) (hjT : j∉T)
    (hn : smallTargetActive (endLift a U false) (endLift a U true) b V T j=false) :
    (c.ql-c.ph).coeff j=0 ∧ (c.qh-c.pl).coeff j=0 := by
  have hnot : ¬ (j∉T ∧ ActiveResidues (smallTargetResidues
      (endLift a U false) (endLift a U true) b V j)) := of_decide_eq_false hn
  obtain ⟨hl,hh⟩ := c.inactive_coefficients j hjN hjT (fun h => hnot ⟨hjT,h⟩)
  simp only [coeff_sub, ← hh, hl, sub_self, and_self]

#print axioms CompatibleProducts.inactive_coefficients
#print axioms CompatibleProducts.inactive_defects
end AiMath.Littlewood
