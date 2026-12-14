module

public import AiMath.LittlewoodBranchRates
public import AiMath.LittlewoodDenseIntegralBound
public import AiMath.LittlewoodSparseWindowAlternative

@[expose] public section

set_option maxHeartbeats 1000000

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

namespace UniformBranchParameters
variable {σ : ℝ} (p : UniformBranchParameters σ)

/-- The actual dense integral-factor event has one uniform exponential rate
for every fixed binary reduction pair in the small-even regime. -/
theorem dense_integral_rate (n k : ℕ) (horder : n≤k)
    (a : Fin (n+1) → Bool) (b : Fin (k+1) → Bool)
    (hab : binaryPolynomial a*binaryPolynomial b=allOnes (n+k+2))
    (hN : 1≤n+k+2) (hα : 16≤p.alpha*((n+k+2:ℕ):ℝ)) (hη : 2≤p.eta*((n+k+2:ℕ):ℝ))
    (hd : p.alpha*((n+k+2:ℕ):ℝ)≤((n+1:ℕ):ℝ))
    (hE : (companionEvenCount a b:ℝ)<p.delta*((n+k+2:ℕ):ℝ)) :
    uniformProbability (fun w : (Fin (n+1) → Bool) × (Fin (k+1) → Bool) =>
      HasSignFactorizationAbove a w.1 b w.2) ≤ Real.exp (-p.alpha*((n+k+2:ℕ):ℝ)/32) := by
  have hab' : binaryPolynomial a*binaryPolynomial b=allOnes ((n+1)+(k+1)) := by
    have hsum : (n+1)+(k+1)=n+k+2 := by omega
    rw [hsum]
    exact hab
  obtain ⟨ha,hb⟩ := binary_factor_constants_true a b (by omega) (by omega) hab'
  have heven := p.small_even_budget (n+k+2) (companionEvenCount a b) hη hE
  apply (dense_integral_factorization_probability n k (n/2) ⌊p.eta*((n+k+2:ℕ):ℝ)⌋₊
    (le_refl _) (Nat.div_le_div_right horder) a b ha hb heven).trans
  have hrate := p.dense_prescription_rate (n+k+2) (n+1) hN hα hd
  simpa only [Nat.add_sub_cancel] using hrate

/-- The high-activity small-factor prescription union also has the same
uniform rate. The entire prescription family is included in this bound. -/
theorem small_activity_rate (d k : ℕ) (hd : 0<d)
    (a : Fin d → Bool) (b : Fin (k+1) → Bool)
    (ha : a ⟨0,hd⟩=true) (hb : b 0=true) (hN : 1≤d+k+1) :
    uniformProbability (fun z : (Fin d → Bool) × (Fin (k+1) → Bool) =>
      ∃ w : WindowPrescription (d+k+1), (windowExceptionSet w).card≤⌊p.eta*((d+k+1:ℕ):ℝ)⌋₊ ∧
        (Nonempty (CompatibleProducts a z.1 b z.2 (d+k+1) (windowExceptionSet w)
          (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)) ∧
        ⌈p.tau*((d+k+1:ℕ):ℝ)⌉₊≤smallTargetActiveCount (endLift a z.1 false) (endLift a z.1 true)
          b z.2 (windowExceptionSet w) (smallSchedule k (k/2) (le_refl _)))) ≤
      Real.exp (-p.alpha*((d+k+1:ℕ):ℝ)/32) :=
  (small_window_union_probability d k (k/2) ⌊p.eta*((d+k+1:ℕ):ℝ)⌋₊ ⌈p.tau*((d+k+1:ℕ):ℝ)⌉₊
    hd (le_refl _) a b ha hb).trans (p.small_prescription_rate (d+k+1) hN)

/-- Plug the single uniform parameter choice into the actual small-factor
alternative. This includes the integer support cutoff of Lemma 2.1. -/
theorem small_integral_alternative (d k : ℕ)
    (a U : Fin d → Bool) (b V : Fin (k+1) → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=k+1)
    (horder : d≤k+1) (v : Fin (d+(k+1)) → Bool) (hAB : A*B=signPolynomial v)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (hneq : A*normalizedReciprocal B≠normalizedReciprocal (signPolynomial v))
    (hα : 16≤p.alpha*((d+(k+1):ℕ):ℝ)) (hη : 2≤p.eta*((d+(k+1):ℕ):ℝ))
    (hsmall : (d:ℝ)<p.alpha*((d+(k+1):ℕ):ℝ))
    (hE : (companionEvenCount a b:ℝ)<p.delta*((d+(k+1):ℕ):ℝ)) :
    (∃ w : WindowPrescription (d+(k+1)), (windowExceptionSet w).card≤⌊p.eta*((d+(k+1):ℕ):ℝ)⌋₊ ∧
      (Nonempty (CompatibleProducts a U b V (d+(k+1)) (windowExceptionSet w)
        (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)) ∧
      ⌈p.tau*((d+(k+1):ℕ):ℝ)⌉₊≤smallTargetActiveCount (endLift a U false) (endLift a U true) b V
        (windowExceptionSet w) (smallSchedule k (k/2) (le_refl _)))) ∨
    HasSparseLargeDivisor (d+(k+1)) ⌊σ*((d+(k+1):ℕ):ℝ)⌋₊ (signPolynomial v) := by
  apply integral_small_factor_window_or_sparse d k ⌊p.eta*((d+(k+1):ℕ):ℝ)⌋₊
    ⌈p.tau*((d+(k+1):ℕ):ℝ)⌉₊ ⌊σ*((d+(k+1):ℕ):ℝ)⌋₊ a U b V A B hA hB hd he horder v hAB ha hb hneq
  · exact p.small_even_budget (d+(k+1)) (companionEvenCount a b) hη hE
  · exact p.sparse_support_budget (d+(k+1)) d hα hsmall

end UniformBranchParameters
#print axioms UniformBranchParameters.dense_integral_rate
#print axioms UniformBranchParameters.small_integral_alternative
end AiMath.Littlewood
