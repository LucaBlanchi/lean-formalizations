module

public import AiMath.QuantumQueryProjectionMeasurement
public import AiMath.QuantumParallelInterrogation

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def retainedFraction (n q : ℕ) : ℝ := (cutoff n q).card / (2:ℝ)^n

 theorem retainedFraction_pos (n q : ℕ) : 0 < retainedFraction n q := by
  have hm : (0:ℝ)<(cutoff n q).card := by exact_mod_cast (cutoff_nonempty n q).card_pos
  exact div_pos hm (by positivity)

 theorem retainedFraction_le_one (n q : ℕ) : retainedFraction n q ≤ 1 := by
  have hc : (cutoff n q).card ≤ 2^n := by
    simpa using Finset.card_le_univ (cutoff n q)
  apply (div_le_one (by positivity : (0:ℝ)<(2:ℝ)^n)).mpr
  exact_mod_cast hc

/-- The explicit measurement in §2 bounds the error of actual physical
unrestricted query algorithms; no low-degree-only/SOS relaxation is used. -/
theorem quantumError_interrogation_upper (n q : ℕ) (f : Cube n → Bool) :
    quantumError n q f ≤ (1-retainedFraction n q)/(2*retainedFraction n q) := by
  let P := cutoffMatrix n q
  let F : Matrix (Cube n) (Cube n) ℝ := Matrix.diagonal (fun x => bitSign (f x))
  let A := P*F*P
  let E := interrogationEffect A (-1)
  have hPt : P.transpose=P := (cutoffKernel_isSymm n q).eq
  have hP : P*P=P := cutoffKernel_idempotent n q
  have hFt : F.transpose=F := by simp [F]
  have hF : F.transpose*F=1 := by
    rw [hFt]
    dsimp [F]
    rw [Matrix.diagonal_mul_diagonal]
    simp
  have hAt : A.transpose=A := by dsimp [A]; simp [hPt,hFt,Matrix.mul_assoc]
  have hA : A.IsHermitian := by simpa [Matrix.IsHermitian] using hAt
  have hcomp : 1-E=interrogationEffect A 1 := by
    have hh := interrogationEffect_sum A hA
    dsimp [E]
    rw [← hh]
    abel
  have hretained : 0 < retainedFraction n q := retainedFraction_pos n q
  apply quantumError_le_projection_measurement n q f E
    (interrogationEffect_posSemidef A hA (-1))
    (hcomp ▸ interrogationEffect_posSemidef A hA 1) _
    (div_nonneg (sub_nonneg.mpr (retainedFraction_le_one n q)) (by positivity))
  intro x
  let s := bitSign (f x)
  have hs : s*s=1 := bitSign_sq _
  have hFx : F *ᵥ Pi.single x 1 = s • Pi.single x 1 := by
    ext y
    by_cases h : y=x
    · subst y; simp [F,s,Matrix.mulVec_diagonal]
    · simp [F,s,Matrix.mulVec_diagonal,Pi.single_apply,h]
  have hdiag : P x x=retainedFraction n q := cutoffKernel_diagonal n q x
  have hα : 0<P x x := hdiag ▸ retainedFraction_pos n q
  have hvec : projectionColumnState n q x =
      (Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1) := by
    rw [hdiag]
    ext y
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_single_one]
    change cutoffKernel n q y x / Real.sqrt (retainedFraction n q) =
      (Real.sqrt (retainedFraction n q))⁻¹ * cutoffKernel n q y x
    ring
  have hb := normalized_interrogation_error_le P F x s hPt hP hFt hF hs hFx hα
  change dotProduct ((Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1))
    (interrogationEffect A (-s) *ᵥ ((Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1))) ≤ _ at hb
  rw [← hvec,hdiag] at hb
  cases hf : f x with
  | false => simpa [hf,s,bitSign,E] using hb
  | true => simpa [hf,s,bitSign,hcomp] using hb

#print axioms quantumError_interrogation_upper
end AiMath.Quantum
