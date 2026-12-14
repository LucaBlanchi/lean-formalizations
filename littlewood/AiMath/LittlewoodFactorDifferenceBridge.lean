module

public import AiMath.LittlewoodFactorDifferenceEnds
public import AiMath.LittlewoodInactiveCoefficients

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- The coefficient equalities at an inactive index force both exposed
ends of the actual companion difference to vanish. -/
theorem factorDifference_inactive_coefficients {d e N : ℕ}
    {a U : Fin d → Bool} {b V : Fin e → Bool}
    {T : Finset ℕ} {rpl rph rql rqh : ℕ → ZMod 8}
    (c : CompatibleProducts a U b V N T rpl rph rql rqh)
    (A B : ℤ[X]) (hA : A.natDegree≤d) (hB : B.natDegree≤e)
    (hA0 : A.coeff 0*A.coeff 0=1) (hB0 : B.coeff 0*B.coeff 0=1)
    (hpl : c.pl=(C (A.coeff 0)*A)*(C (B.coeff 0)*B))
    (hph : c.ph=reflect d A*reflect e B)
    (hql : c.ql=(C (A.coeff 0)*A)*reflect e B)
    (hqh : c.qh=reflect d A*(C (B.coeff 0)*B))
    (j : ℕ) (hjN : j≤N) (hjT : j∉T)
    (hn : smallTargetActive (endLift a U false) (endLift a U true) b V T j=false) :
    (factorDifference A B d e).coeff j=0 ∧
      (reflect (d+e) (factorDifference A B d e)).coeff j=0 := by
  obtain ⟨hl,hh⟩ := c.inactive_defects j hjN hjT hn
  have hlow : c.ql-c.ph=C (A.coeff 0*B.coeff 0)*factorDifference A B d e := by
    rw [hql,hph]
    exact factorDifference_lower A B d e hA0 hB0
  have hupp : c.qh-c.pl=reflect (d+e) (factorDifference A B d e) := by
    rw [hqh,hpl]
    exact (reflect_factorDifference A B d e hA hB).symm
  rw [hlow,coeff_C_mul] at hl
  rw [hupp] at hh
  have hAz : A.coeff 0≠0 := by intro h; simp [h] at hA0
  have hBz : B.coeff 0≠0 := by intro h; simp [h] at hB0
  exact ⟨(mul_eq_zero.mp hl).resolve_left (mul_ne_zero hAz hBz),hh⟩

#print axioms factorDifference_inactive_coefficients
end AiMath.Littlewood
