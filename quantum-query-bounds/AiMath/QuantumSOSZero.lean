module

public import AiMath.QuantumSOSFourier

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem projection_eq_one_of_diag (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P) (hd : ∀i,P i i=1) : P=1 := by
  let R : Matrix ι ι ℝ := 1-P
  have hRt : R.transpose=R := by simp [R,hPt]
  have hR : R*R=R := by
    dsimp [R]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hP]
    abel
  have hzero : R=0 := by
    ext i j
    have hs := projection_column_square_sum R hRt hR j
    have hj : R j j=0 := by simp [R,hd]
    rw [hj] at hs
    have hi : (R i j)^2≤0 := by
      rw [← hs]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (R k j)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  exact sub_eq_zero.mp hzero |>.symm

 theorem negativeMass_identity_zero (l : ι → ℝ)
    (hdual : ∀p,isSOS (LinearMap.range (1 : Matrix ι ι ℝ).mulVecLin) p → 0≤pairing l p) :
    negativeMass l=0 := by
  have hl : ∀i,0≤l i := by
    intro i
    have hs : isSOS (LinearMap.range (1 : Matrix ι ι ℝ).mulVecLin)
        (fun j => ((Pi.single i (1:ℝ) : ι → ℝ) j)^2) := by
      refine ⟨1,fun _ => Pi.single i 1,?_,?_⟩
      · intro _
        exact ⟨Pi.single i 1,by simp⟩
      · simp
    simpa [pairing,Pi.single_apply] using hdual _ hs
  simp [negativeMass,max_eq_left (neg_nonpos.mpr (hl _))]

 theorem quantum_sos_upper (n q : ℕ) :
    worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)≤
      min (1/2) ((missingFraction n q)^2/
        ((missingFraction n q)^2+(1-missingFraction n q)^2)) := by
  obtain ⟨l,hl,heq,_⟩ := quantum_sos_dual_formula n q
  apply le_min
  · rw [heq]
    have hb := negativeMass_le_half_absoluteMass l
      (hl.1 _ (isSOS_one _ (cutoff_one_mem n q)))
    simpa only [hl.2] using hb
  · have hg0 : 0≤missingFraction n q := by
      unfold missingFraction
      positivity
    rcases eq_or_lt_of_le hg0 with hz | hp
    · have hPm : cutoffMatrix n q=1 := by
        apply projection_eq_one_of_diag _ (cutoffKernel_isSymm n q).eq
          (cutoffKernel_idempotent n q)
        intro i
        change cutoffKernel n q i i=1
        rw [cutoffKernel_diagonal]
        change retainedFraction n q=1
        linarith [retainedFraction_complement n q]
      rw [heq]
      have hn : negativeMass l=0 := by
        apply negativeMass_identity_zero l
        simpa only [hPm] using hl.1
      rw [hn,← hz]
      norm_num
    · exact quantum_sos_upper_of_pos n q hp

#print axioms quantum_sos_upper
end AiMath.Quantum
