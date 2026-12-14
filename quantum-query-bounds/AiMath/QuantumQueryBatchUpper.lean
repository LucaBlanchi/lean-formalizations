module

public import AiMath.QuantumQueryBatchUpperTransfer
public import AiMath.QuantumQueryBatchUpperEffect
public import AiMath.QuantumQueryInterrogationUpper

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

/-- The uniform canonical state with the explicit interrogation measurement
is a literal simultaneous-bit-query algorithm, with the printed γ/(2α) error. -/
theorem parallelError_interrogation_upper (n q : ℕ) (f : Cube n → Bool) :
    parallelError n q f ≤ (1-retainedFraction n q)/(2*retainedFraction n q) := by
  let P := cutoffMatrix n q
  let F : Matrix (Cube n) (Cube n) ℝ := Matrix.diagonal (fun x => bitSign (f x))
  let A := P*F*P
  let E0 := interrogationEffect A 1
  let T := cutoffWalshEmbedding n q
  let Ec := T.transpose*E0*T
  let u : RetainedFourier n q → ℝ := fun _ => retainedUniformWeight n q
  have hu : (∑ S,(u S)^2)=1 := retainedUniformWeight_unit n q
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
  have hcomp : 1-E0=interrogationEffect A (-1) := by
    have hh := interrogationEffect_sum A hA
    dsimp [E0]
    rw [← hh]
    abel
  have hE0 := interrogationEffect_posSemidef A hA 1
  have hE0c : (1-E0).PosSemidef := by
    rw [hcomp]
    exact interrogationEffect_posSemidef A hA (-1)
  have hc := cutoffWalsh_compressed_effect n q E0 hE0 hE0c
  have hα := retainedFraction_pos n q
  apply parallelError_le_canonical n q f u hu Ec hc.1 hc.2 _
    (div_nonneg (sub_nonneg.mpr (retainedFraction_le_one n q)) (by positivity))
  intro x
  have hstate : T *ᵥ canonicalParallelState q u x=projectionColumnState n q x :=
    cutoffWalshEmbedding_projection n q x
  have hplus := cutoffWalsh_Born n q E0 (canonicalParallelState q u x)
  rw [hstate] at hplus
  have hminus := cutoffWalsh_Born n q (1-E0) (canonicalParallelState q u x)
  rw [hstate] at hminus
  have hEcComp : 1-Ec=T.transpose*(1-E0)*T := by
    dsimp [Ec]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,cutoffWalshEmbedding_isometry]
  have hprobplus : canonicalParallelAcceptance q Ec u x=
      projectionColumnState n q x ⬝ᵥ (E0 *ᵥ projectionColumnState n q x) := hplus.symm
  have hprobminus : canonicalParallelAcceptance q (1-Ec) u x=
      projectionColumnState n q x ⬝ᵥ ((1-E0) *ᵥ projectionColumnState n q x) := by
    change canonicalParallelState q u x ⬝ᵥ ((1-Ec) *ᵥ canonicalParallelState q u x)=_
    rw [hEcComp]
    exact hminus.symm
  let s := bitSign (f x)
  have hs : s*s=1 := bitSign_sq _
  have hFx : F *ᵥ Pi.single x 1 = s • Pi.single x 1 := by
    ext y
    by_cases h : y=x
    · subst y; simp [F,s,Matrix.mulVec_diagonal]
    · simp [F,s,Matrix.mulVec_diagonal,h]
  have hdiag : P x x=retainedFraction n q := cutoffKernel_diagonal n q x
  have hαx : 0<P x x := hdiag ▸ retainedFraction_pos n q
  have hvec : projectionColumnState n q x=(Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1) := by
    rw [hdiag]
    ext y
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_single_one]
    change cutoffKernel n q y x/Real.sqrt (retainedFraction n q)=
      (Real.sqrt (retainedFraction n q))⁻¹*cutoffKernel n q y x
    ring
  have hb := normalized_interrogation_error_le P F x s hPt hP hFt hF hs hFx hαx
  change dotProduct ((Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1))
    (interrogationEffect A (-s) *ᵥ ((Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1)))≤_ at hb
  rw [← hvec,hdiag] at hb
  cases hf : f x with
  | true => simpa [hf,s,bitSign,hprobplus,E0] using hb
  | false =>
    simp only [hf,Bool.false_eq_true,ite_false]
    rw [← canonicalParallelAcceptance_complement q Ec u hu x,hprobminus,hcomp]
    simpa [hf,s,bitSign] using hb

/-- A fair coin is a physical parallel algorithm, including a zero-query budget. -/
theorem parallelError_le_half (n q : ℕ) (f : Cube n → Bool) : parallelError n q f≤(1/2:ℝ) := by
  let u : RetainedFourier n q → ℝ := fun _ => retainedUniformWeight n q
  have hu : (∑ S,(u S)^2)=1 := retainedUniformWeight_unit n q
  let E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ := (1/2:ℝ) • 1
  have hE : E.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hc : 1-E=E := by
    ext i j
    by_cases h : i=j <;> simp [E,Matrix.one_apply,h] <;> norm_num
  have hEc : (1-E).PosSemidef := by rw [hc]; exact hE
  apply parallelError_le_canonical n q f u hu E hE hEc _ (by norm_num)
  intro x
  have hp : canonicalParallelAcceptance q E u x=(1/2:ℝ) := by
    simp only [canonicalParallelAcceptance,E,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_smul,smul_eq_mul,canonicalParallelState_norm_square,hu]
    norm_num
  rw [hp]
  split_ifs <;> norm_num

 theorem parallelError_upper (n q : ℕ) (f : Cube n → Bool) :
    parallelError n q f≤min (1/2:ℝ) ((1-retainedFraction n q)/(2*retainedFraction n q)) :=
  le_min (parallelError_le_half n q f) (parallelError_interrogation_upper n q f)

 theorem worstParallelError_upper (n q : ℕ) :
    worstParallelError n q≤min (1/2:ℝ) ((1-retainedFraction n q)/(2*retainedFraction n q)) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  exact parallelError_upper n q f

#print axioms worstParallelError_upper
end AiMath.Quantum
