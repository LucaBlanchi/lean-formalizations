module

public import AiMath.LittlewoodNonsparseLift
public import AiMath.LittlewoodUniformBranchBounds

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

namespace UniformBranchParameters
variable {σ : ℝ} (p : UniformBranchParameters σ)

/-- High-activity bound in the canonical degree convention d+(k+1), so no
transport of dependent prescription words is hidden in the statement. -/
theorem canonical_small_activity_rate (d k : ℕ) (hd : 0<d)
    (a : Fin d → Bool) (b : Fin (k+1) → Bool)
    (ha : a ⟨0,hd⟩=true) (hb : b 0=true) (hN : 1≤d+(k+1)) :
    uniformProbability (fun z : (Fin d → Bool) × (Fin (k+1) → Bool) =>
      ∃ w : WindowPrescription (d+(k+1)),
        (windowExceptionSet w).card≤⌊p.eta*((d+(k+1):ℕ):ℝ)⌋₊ ∧
        (Nonempty (CompatibleProducts a z.1 b z.2 (d+(k+1)) (windowExceptionSet w)
          (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)) ∧
        ⌈p.tau*((d+(k+1):ℕ):ℝ)⌉₊≤smallTargetActiveCount (endLift a z.1 false) (endLift a z.1 true)
          b z.2 (windowExceptionSet w) (smallSchedule k (k/2) (le_refl _)))) ≤
      Real.exp (-p.alpha*((d+(k+1):ℕ):ℝ)/32) := by
  apply le_trans (window_union_probability_bound (d+(k+1)) ⌊p.eta*((d+(k+1):ℕ):ℝ)⌋₊ _
    ((1/2:ℝ)^⌈p.tau*((d+(k+1):ℕ):ℝ)⌉₊) ?_) (p.small_prescription_rate (d+(k+1)) hN)
  intro w _hw
  have h := small_compatible_probability d k (k/2) hd (le_refl _) a b ha hb (windowExceptionSet w)
    (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)
    ⌈p.tau*((d+(k+1):ℕ):ℝ)⌉₊
  have heq : d+k+1=d+(k+1) := by omega
  simpa only [heq] using h

/-- Once the sparse event is removed, every actual small-factor companion
is in the complete high-activity union, giving a uniform exponential bound. -/
theorem small_nonsparse_lift_rate (d k : ℕ) (hdpos : 0<d) (horder : d≤k+1)
    (a : Fin d → Bool) (b : Fin (k+1) → Bool)
    (hab : binaryPolynomial a*binaryPolynomial b=allOnes (d+(k+1)))
    (hα : 16≤p.alpha*((d+(k+1):ℕ):ℝ)) (hη : 2≤p.eta*((d+(k+1):ℕ):ℝ))
    (hsmall : (d:ℝ)<p.alpha*((d+(k+1):ℕ):ℝ))
    (hE : (companionEvenCount a b:ℝ)<p.delta*((d+(k+1):ℕ):ℝ)) :
    uniformProbability (fun z : (Fin d → Bool) × (Fin (k+1) → Bool) =>
      HasNonsparseCompanionAbove a z.1 b z.2 ⌊σ*((d+(k+1):ℕ):ℝ)⌋₊) ≤
        Real.exp (-p.alpha*((d+(k+1):ℕ):ℝ)/32) := by
  obtain ⟨ha,hb⟩ := binary_factor_constants_true a b hdpos (by omega) hab
  apply le_trans (uniformProbability_mono (fun z hz => ?_))
    (p.canonical_small_activity_rate d k hdpos a b ha hb (by omega))
  obtain ⟨A,B,hA,hB,hd,he,hmA,hmB,v,hAB,hneq,hsparse⟩ := hz
  obtain hhigh | hs := p.small_integral_alternative d k a z.1 b z.2 A B hA hB hd he horder v hAB
    hmA hmB hneq hα hη hsmall hE
  · exact hhigh
  · exact (hsparse hs).elim

/-- The dense lift bound also holds after removing the sparse event; removal
is used only to join it to the other branches, not as a conditioning law. -/
theorem dense_nonsparse_lift_rate (n k : ℕ) (horder : n≤k)
    (a : Fin (n+1) → Bool) (b : Fin (k+1) → Bool)
    (hab : binaryPolynomial a*binaryPolynomial b=allOnes ((n+1)+(k+1)))
    (hα : 16≤p.alpha*(((n+1)+(k+1):ℕ):ℝ)) (hη : 2≤p.eta*(((n+1)+(k+1):ℕ):ℝ))
    (hd : p.alpha*(((n+1)+(k+1):ℕ):ℝ)≤((n+1:ℕ):ℝ))
    (hE : (companionEvenCount a b:ℝ)<p.delta*(((n+1)+(k+1):ℕ):ℝ)) :
    uniformProbability (fun z : (Fin (n+1) → Bool) × (Fin (k+1) → Bool) =>
      HasNonsparseCompanionAbove a z.1 b z.2 ⌊σ*(((n+1)+(k+1):ℕ):ℝ)⌋₊) ≤
        Real.exp (-p.alpha*(((n+1)+(k+1):ℕ):ℝ)/32) := by
  have heq : (n+1)+(k+1)=n+k+2 := by omega
  have hbound := p.dense_integral_rate n k horder a b (by simpa only [heq] using hab) (by omega)
    (by simpa only [heq] using hα) (by simpa only [heq] using hη)
    (by simpa only [heq] using hd) (by simpa only [heq] using hE)
  calc
    _ ≤ uniformProbability (fun z : (Fin (n+1) → Bool) × (Fin (k+1) → Bool) =>
        HasSignFactorizationAbove a z.1 b z.2) :=
      uniformProbability_mono (fun z hz => nonsparse_companion_is_sign_factorization a z.1 b z.2 _ hz)
    _ ≤ Real.exp (-p.alpha*((n+k+2:ℕ):ℝ)/32) := hbound
    _ = _ := by rw [heq]

end UniformBranchParameters
#print axioms UniformBranchParameters.small_nonsparse_lift_rate
#print axioms UniformBranchParameters.dense_nonsparse_lift_rate
end AiMath.Littlewood
