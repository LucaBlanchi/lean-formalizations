module

public import AiMath.LittlewoodSignedResidueConditioning
public import AiMath.LittlewoodUniformInstances
public import OdlyzkoPoonen.Arithmetic.OppositeResiduePairs
public import OdlyzkoPoonen.Analysis.ResidueExponentialBound

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Average the exact conditional estimate over all masks, central bits and
constant signs, preserving the original uniform sign model. -/
theorem sign_reciprocal_divisor_pair_bound {m q a : ℕ}
    (hq : 0<q) (ha : a<q) (s : Finset (Fin (m/2)))
    (hs : ∀ j∈s, ((lowerWordIndex j).val+1)%q=a ∧ ((upperWordIndex j).val+1)%q=a) :
    uniformProbability (fun v : Fin (m+1) → Bool =>
      HasSignSeparatedReciprocalDivisor m q (signPolynomial v)) ≤
        ((m+1:ℕ):ℝ)*(3/4:ℝ)^s.card := by
  rw [uniformProbability_endpoint_sign_split m]
  apply uniformAverage_le
  intro s₀
  calc
    _ = uniformProbability (fun w : Fin m → Bool =>
        HasSignSeparatedReciprocalDivisor m q (endpointSignPolynomial s₀ (signTwist s₀ w))) :=
      (uniformProbability_signTwist s₀ (fun w => HasSignSeparatedReciprocalDivisor m q
        (endpointSignPolynomial s₀ w))).symm
    _ = uniformAverage (fun c : Fin (m/2) → Bool => uniformAverage (fun z : Fin (m%2) → Bool =>
        uniformProbability (fun u : Fin (m/2) → Bool => HasSignSeparatedReciprocalDivisor m q
          (endpointSignPolynomial s₀ (signTwist s₀ (assembleOppositeWord u c z)))))) :=
      uniformProbability_oppositeWord m _
    _ ≤ uniformAverage (fun c : Fin (m/2) → Bool => ((m+1:ℕ):ℝ)*(1/2:ℝ)^selectedTrueCount s c) := by
      apply uniformAverage_mono
      intro c
      apply uniformAverage_le
      intro z
      simpa only [Nat.cast_add,Nat.cast_one] using sign_reciprocal_divisor_conditioned_le hq ha s hs s₀ c z
    _ = _ := by
      simp_rw [mul_comm (((m+1:ℕ):ℝ))]
      rw [uniformAverage_mul_right]
      congr 1
      have hm := uniformAverage_selectedTrueHalfWeight s
      exact (uniformAverage_fintype_congr _ _ _).trans hm

/-- Exponential loss for a fixed determining prime, still allowing its
irreducible divisor to be selected by the signed reciprocal sum. -/
theorem sign_reciprocal_divisor_prime_bound {m q : ℕ} {B : ℝ}
    (hq : q.Prime) (hq3 : 3≤q) (hqn : 4*q≤m+1) (hqB : (q:ℝ)≤B) :
    uniformProbability (fun v : Fin (m+1) → Bool =>
      HasSignSeparatedReciprocalDivisor m q (signPolynomial v)) ≤
        ((m+1:ℕ):ℝ)*Real.exp (-((m+1:ℕ):ℝ)/(16*B)) := by
  obtain ⟨a,ha,hdouble⟩ := exists_half_residue (hq.odd_of_ne_two (by omega)) (m+1)
  let s := oppositeResiduePairs m q a
  have hcard : ((m+1:ℕ):ℝ)/(4*q)≤s.card := by
    have h := oppositeResiduePairs_card_ge_degree (n:=m+1) (q:=q) (a:=a) hq.pos ha hqn
    have he : (m+1)-1=m := by omega
    have hc := congrArg (fun t : ℕ => (oppositeResiduePairs t q a).card) he
    rw [hc] at h
    exact h
  apply (sign_reciprocal_divisor_pair_bound hq.pos ha s (oppositeResiduePairs_positions ha hdouble)).trans
  exact mul_le_mul_of_nonneg_left (three_quarters_pow_le_exp hq.pos hqB hcard) (Nat.cast_nonneg (m+1))

#print axioms sign_reciprocal_divisor_prime_bound
end AiMath.Littlewood
