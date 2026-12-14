module

public import AiMath.QuantumMatrixSpectralOrder
public import AiMath.QuantumMatrixWeights

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every actual binary POVM effect satisfies G²≤G. -/
theorem psd_effect_square_defect
    (G : Matrix ι ι ℝ) (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    (G-G*G).PosSemidef := by
  have hHerm : G.IsHermitian := hG.isHermitian
  have hSelf : IsSelfAdjoint G := hHerm.isSelfAdjoint
  have hone : cfc (fun _ : ℝ => 1) G = (1 : Matrix ι ι ℝ) := cfc_const_one ℝ G hHerm
  have hid : cfc (fun x : ℝ => x) G = G := cfc_id' ℝ G hHerm
  have hupper : cfc (fun x : ℝ => 1-x) G = 1-G := by
    rw [cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => x) G (by fun_prop) (by fun_prop), hone, hid]
  have hpoly : cfc (fun x : ℝ => x-x*x) G = G-G*G := by
    rw [cfc_sub (fun x : ℝ => x) (fun x : ℝ => x*x) G (by fun_prop) (by fun_prop), hid,
      cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) G (by fun_prop) (by fun_prop), hid]
  have hlow : ∀ x ∈ spectrum ℝ G, 0 ≤ x :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg G hSelf).mp hG.nonneg
  have hhi : ∀ x ∈ spectrum ℝ G, 0 ≤ 1-x := by
    apply (cfc_nonneg_iff (fun x : ℝ => 1-x) G (by fun_prop) hSelf).mp
    rw [hupper]
    exact hGc.nonneg
  have hn : 0 ≤ cfc (fun x : ℝ => x-x*x) G := by
    apply cfc_nonneg
    intro x hx
    nlinarith [mul_nonneg (hlow x hx) (hhi x hx)]
  rw [hpoly] at hn
  exact Matrix.nonneg_iff_posSemidef.mp hn

/-- The bias test W=2G−I of an actual binary POVM has square defect PSD. -/
theorem effect_bias_square_defect
    (G : Matrix ι ι ℝ) (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    (1-(G+G-1)*(G+G-1)).PosSemidef := by
  have heq : 1-(G+G-1)*(G+G-1) = (4 : ℝ) • (G-G*G) := by
    rw [show (4 : ℝ) = 1+1+1+1 by norm_num]
    simp only [add_smul, one_smul]
    noncomm_ring
  rw [heq]
  exact (psd_effect_square_defect G hG hGc).smul (by norm_num)

/-- Each row and column of a real binary-POVM bias matrix has squared
mass at most one. These are the exact hypotheses of the weighted trace
inequality, without any optimal-measurement or spectral-sign assumption. -/
theorem effect_bias_row_column_square_le
    (G : Matrix ι ι ℝ) (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    (∀ i, ∑ j, ((G+G-1) i j)^2 ≤ 1) ∧
      (∀ j, ∑ i, ((G+G-1) i j)^2 ≤ 1) := by
  let W := G+G-1
  have ht : W.transpose = W := by
    have htG : G.transpose = G := by simpa [Matrix.IsHermitian] using hG.isHermitian
    dsimp [W]
    simp [htG]
  have hs : ∀ i j, W j i = W i j := fun i j =>
    congrArg (fun M : Matrix ι ι ℝ => M i j) ht
  have hdef : (1-W*W).PosSemidef := effect_bias_square_defect G hG hGc
  have hrow : ∀ i, ∑ j, (W i j)^2 ≤ 1 := by
    intro i
    have hd := hdef.diag_nonneg (i := i)
    have heq : (∑ j, W i j * W j i) = ∑ j, (W i j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hs i j]
      ring
    simp only [Matrix.sub_apply, Matrix.one_apply, eq_self, ite_true, Matrix.mul_apply] at hd
    rw [heq] at hd
    linarith
  constructor
  · exact hrow
  · intro j
    calc
      (∑ i, (W i j)^2) = ∑ i, (W j i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hs i j]
      _ ≤ 1 := hrow j

/-- The squared-bias estimate directly for any actual binary POVM. -/
theorem effect_weighted_trace_square_le
    (U G : Matrix ι ι ℝ) (u : ι → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu : ∑ i, (u i)^2 = 1)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    (∑ i, ∑ j, u i * u j * U i j * (G+G-1) i j)^2 ≤
      ∑ i, ∑ j, u i * u j * (U i j)^2 := by
  have h := effect_bias_row_column_square_le G hG hGc
  exact contraction_weighted_trace_square_le U (G+G-1) u hu0 hu h.1 h.2

/-- Matrix trace form of the weighted entry sum, for the actual diagonal
sandwich appearing in a parallel-query bias. -/
theorem weighted_bias_trace_expansion
    (U W : Matrix ι ι ℝ) (u : ι → ℝ) (hU : U.IsHermitian) :
    Matrix.trace (W*(Matrix.diagonal u * U * Matrix.diagonal u)) =
      ∑ i, ∑ j, u i * u j * U i j * W i j := by
  have ht : U.transpose = U := by simpa [Matrix.IsHermitian] using hU
  have hs : ∀ i j, U j i = U i j := fun i j =>
    congrArg (fun M : Matrix ι ι ℝ => M i j) ht
  change (∑ i, ∑ j, W i j * (Matrix.diagonal u * U * Matrix.diagonal u) j i) = _
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j]
  ring

/-- Literal bias-trace square bound for any real binary POVM and
nonnegative normalized parallel-query weights. -/
theorem binary_povm_weighted_bias_square_le
    (U G : Matrix ι ι ℝ) (u : ι → ℝ) (hU : U.IsHermitian)
    (hu0 : ∀ i, 0 ≤ u i) (hu : ∑ i, (u i)^2 = 1)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    (Matrix.trace ((G+G-1)*(Matrix.diagonal u * U * Matrix.diagonal u)))^2 ≤
      ∑ i, ∑ j, u i * u j * (U i j)^2 := by
  rw [weighted_bias_trace_expansion U (G+G-1) u hU]
  exact effect_weighted_trace_square_le U G u hu0 hu hG hGc

#print axioms effect_weighted_trace_square_le
#print axioms binary_povm_weighted_bias_square_le

end AiMath.Quantum
