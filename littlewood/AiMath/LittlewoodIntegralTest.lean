module

public import AiMath.LittlewoodTargetPaths
public import AiMath.LittlewoodCompatibleTest

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- The test imposed by the tree is a necessary consequence of an actual
integral product identity and compatible exceptional prescriptions. -/
theorem integral_identity_targetPasses {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool)
    (pl ph ql qh : ℤ[X])
    (hpl : pl.coeff 0=1) (hph : ph.coeff 0=1)
    (hql : ql.coeff 0=1) (hqh : qh.coeff 0=1) (heq : pl*ph=ql*qh)
    (hmpl : pl.map (Int.castRingHom (ZMod 4))=endLift a U false * endLift b V false)
    (hmph : ph.map (Int.castRingHom (ZMod 4))=endLift a U true * endLift b V true)
    (hmql : ql.map (Int.castRingHom (ZMod 4))=endLift a U false * endLift b V true)
    (hmqh : qh.map (Int.castRingHom (ZMod 4))=endLift a U true * endLift b V false)
    (N : ℕ) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (hp : ∀ p r, (p,r) ∈ [(pl,rpl),(ph,rph),(ql,rql),(qh,rqh)] →
      (∀ i ≤ N, i ∈ T → r i=(p.coeff i : ZMod 8)) ∧
      (∀ i ≤ N, i ∉ T → p.coeff i=1 ∨ p.coeff i= -1))
    (j : ℕ) (hj : 0<j) (hjN : j ≤ N) (hjT : j∉T) :
    targetPasses a U b V T rpl rph rql rqh j := by
  have h := compatible_prescription_equation pl ph ql qh hpl hph hql hqh heq
    N T rpl rph rql rqh hp j hj hjN
  unfold targetPasses polynomialPrescriptionRhs
  rw [← hmpl, ← hmph, ← hmql, ← hmqh]
  simpa [prescribedCoeff, hjT, signCurrent] using h

#print axioms integral_identity_targetPasses
end AiMath.Littlewood
