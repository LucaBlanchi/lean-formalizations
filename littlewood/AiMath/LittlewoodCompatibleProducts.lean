module

public import AiMath.LittlewoodIntegralTest

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- Actual integral data above a sampled pair of factor lifts. The sign and
residue requirements are imposed only in the finite coefficient window 0..N.
No condition is imposed on the zero coefficients beyond the window. -/
structure CompatibleProducts {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool)
    (N : ℕ) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) where
  pl : ℤ[X]
  ph : ℤ[X]
  ql : ℤ[X]
  qh : ℤ[X]
  pl_zero : pl.coeff 0=1
  ph_zero : ph.coeff 0=1
  ql_zero : ql.coeff 0=1
  qh_zero : qh.coeff 0=1
  identity : pl*ph=ql*qh
  pl_map : pl.map (Int.castRingHom (ZMod 4))=endLift a U false * endLift b V false
  ph_map : ph.map (Int.castRingHom (ZMod 4))=endLift a U true * endLift b V true
  ql_map : ql.map (Int.castRingHom (ZMod 4))=endLift a U false * endLift b V true
  qh_map : qh.map (Int.castRingHom (ZMod 4))=endLift a U true * endLift b V false
  prescribed : ∀ p r, (p,r) ∈ [(pl,rpl),(ph,rph),(ql,rql),(qh,rqh)] →
    (∀ i ≤ N, i ∈ T → r i=(p.coeff i : ZMod 8)) ∧
    (∀ i ≤ N, i ∉ T → p.coeff i=1 ∨ p.coeff i= -1)

/-- Each compatible integral realization passes every needed local test,
even though the realization is not part of the sampled probability space. -/
theorem CompatibleProducts.passes {d e : ℕ}
    {a U : Fin d → Bool} {b V : Fin e → Bool}
    {N : ℕ} {T : Finset ℕ} {rpl rph rql rqh : ℕ → ZMod 8}
    (c : CompatibleProducts a U b V N T rpl rph rql rqh)
    (j : ℕ) (hj : 0<j) (hjN : j≤N) (hjT : j∉T) :
    targetPasses a U b V T rpl rph rql rqh j :=
  integral_identity_targetPasses a U b V c.pl c.ph c.ql c.qh
    c.pl_zero c.ph_zero c.ql_zero c.qh_zero c.identity
    c.pl_map c.ph_map c.ql_map c.qh_map N T rpl rph rql rqh c.prescribed j hj hjN hjT

#print axioms CompatibleProducts.passes
end AiMath.Littlewood
