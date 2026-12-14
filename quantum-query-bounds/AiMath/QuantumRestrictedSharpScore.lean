module

public import AiMath.QuantumRestrictedExternal
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum

/-- Scalar score comparison for the sharp half-parameter barrier schedule.
It uses the refined potential invariant Ψ≤t/b rather than the upstream
library's conservative invariant Ψ≤4t. -/
theorem restricted_sharp_score_scalar
    (t b b' δ ψ Δ : ℝ) (hb : 0 < b) (hb' : 0 < b') (hδ : 0 < δ)
    (hstep : b'=b-δ) (hcurve : b+δ*t=1/2)
    (hΔ : 0 ≤ Δ) (hpot : ψ+Δ ≤ t/b) :
    let L := (t+1)/b'-ψ
    0 < L ∧
      1+δ*ψ+b'*Δ+L*(δ*t+δ*b'*ψ) ≤ L*(1-b') := by
  let L := (t+1)/b'-ψ
  let C := (t+1)/b'-t/b
  have hCeq : C=(1/2)/(b*b') := by
    dsimp [C]
    field_simp [hb.ne', hb'.ne']
    nlinarith
  have hC : 0 < C := by rw [hCeq]; positivity
  have hLC : Δ+C ≤ L := by dsimp [C,L]; linarith
  have hL : 0 < L := by linarith
  have hLmul : b'*L=t+1-b'*ψ := by
    dsimp [L]
    field_simp [hb'.ne'] <;> ring
  have hLδ := congrArg (fun x : ℝ => δ*x) hLmul
  have hbracket : 1-b'-δ*t-δ*b'*ψ = b+δ*b'*L := by nlinarith
  have hconstant' : 1+δ*ψ+δ*L=(1/2)/b' := by
    apply (eq_div_iff hb'.ne').mpr
    nlinarith
  have hbC : b*C=(1/2)/b' := by
    rw [hCeq]
    field_simp [hb.ne', hb'.ne'] <;> ring
  have hidentity :
      L*(1-b')-(1+δ*ψ+b'*Δ+L*(δ*t+δ*b'*ψ)) =
      δ*(b'*L^2+2*L-C)+b'*(L-Δ-C) := by
    calc
      _ = L*(1-b'-δ*t-δ*b'*ψ)-(1+δ*ψ+b'*Δ) := by ring
      _ = L*(b+δ*b'*L)-((1/2)/b'-δ*L+b'*Δ) := by
        rw [hbracket]
        congr 1
        nlinarith [hconstant']
      _ = _ := by rw [← hbC, hstep]; ring
  have hinside : 0 ≤ b'*L^2+2*L-C := by
    nlinarith [mul_nonneg hb'.le (sq_nonneg L)]
  have hn := add_nonneg (mul_nonneg hδ.le hinside)
    (mul_nonneg hb'.le (show 0 ≤ L-Δ-C by linarith))
  refine ⟨hL, ?_⟩
  rw [← hidentity] at hn
  linarith

#print axioms InnerProductSpace.exists_finset_restricted_invertibility_of_bessel
#print axioms Matrix.posDef_gramMatrix_snoc_and_potential_eq
#print axioms restricted_sharp_score_scalar

end AiMath.Quantum
