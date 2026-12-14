module

public import AiMath.QuantumProbabilitySigns
public import AiMath.QuantumMatrixChernoffTrace
public import OdlyzkoPoonen.Probability.FiniteBounds
public import OdlyzkoPoonen.Probability.UniformTransport

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix OdlyzkoPoonen
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Flip a single coordinate of the actual finite independent sign law. -/
def signCoordinateFlip (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun w j := if j=i then !(w j) else w j
  invFun w j := if j=i then !(w j) else w j
  left_inv w := by funext j; by_cases h : j=i <;> simp [h]
  right_inv w := by funext j; by_cases h : j=i <;> simp [h]

noncomputable def signMatrixSum (A : ι → Matrix κ κ ℝ) (w : ι → Bool) : Matrix κ κ ℝ :=
  ∑ i, fairSign (w i) • A i

@[simp] theorem fairSign_not (b : Bool) : fairSign (!b) = -fairSign b := by
  cases b <;> norm_num [fairSign]

omit [Fintype κ] [DecidableEq κ] in
theorem signMatrixSum_difference (A : ι → Matrix κ κ ℝ) (w : ι → Bool) (i : ι) :
    signMatrixSum A w-signMatrixSum A (signCoordinateFlip i w) = (2*fairSign (w i)) • A i := by
  unfold signMatrixSum
  rw [← Finset.sum_sub_distrib]
  apply (Finset.sum_eq_single i ?_ ?_).trans
  · simp [signCoordinateFlip,two_mul,add_smul]
  · intro j _ hji
    simp [signCoordinateFlip,hji]
  · simp

/-- Antisymmetry of one coordinate transfers a flipped scalar observable. -/
theorem sign_flip_average (i : ι) (h : (ι → Bool) → ℝ) :
    uniformAverage (fun w => fairSign (w i)*h (signCoordinateFlip i w)) =
      -uniformAverage (fun w => fairSign (w i)*h w) := by
  have he := uniformAverage_equiv (signCoordinateFlip i)
    (fun w => fairSign (w i)*h (signCoordinateFlip i w))
  have hf : (fun w : ι → Bool => fairSign ((signCoordinateFlip i w) i)*
      h (signCoordinateFlip i (signCoordinateFlip i w))) =
      (fun w => -(fairSign (w i)*h w)) := by
    funext w
    have hinv := (signCoordinateFlip i).left_inv w
    change (signCoordinateFlip i ((signCoordinateFlip i) w)) = w at hinv
    rw [hinv]
    simp [signCoordinateFlip]
  rw [hf] at he
  simpa only [uniformAverage,Finset.sum_neg_distrib,neg_div] using he.symm

theorem uniformAverage_const_mul {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAverage (fun a => c*f a) = c*uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum,mul_div_assoc]

/-- Exact finite exchangeable-pair identity for trace moments. -/
theorem trace_exchangeable_identity (A : ι → Matrix κ κ ℝ) (m : ℕ) :
    (∑ i, uniformAverage (fun w : ι → Bool =>
      trace ((signMatrixSum A w-signMatrixSum A (signCoordinateFlip i w))*
        ((signMatrixSum A w)^m-(signMatrixSum A (signCoordinateFlip i w))^m)))) =
      4*uniformAverage (fun w : ι → Bool => trace ((signMatrixSum A w)^(m+1))) := by
  have h (i : ι) : uniformAverage (fun w : ι → Bool =>
      trace ((signMatrixSum A w-signMatrixSum A (signCoordinateFlip i w))*
        ((signMatrixSum A w)^m-(signMatrixSum A (signCoordinateFlip i w))^m))) =
      4*uniformAverage (fun w : ι → Bool => fairSign (w i)*trace (A i*(signMatrixSum A w)^m)) := by
    simp only [signMatrixSum_difference,smul_mul,trace_smul,mul_sub,trace_sub,mul_assoc,smul_eq_mul]
    rw [uniformAverage_sub,uniformAverage_const_mul,uniformAverage_const_mul,
      sign_flip_average i (fun w => trace (A i*(signMatrixSum A w)^m))]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum,← uniformAverage_sum]
  congr 1
  congr 1
  funext w
  rw [pow_succ',signMatrixSum,Finset.sum_mul,trace_sum]
  simp only [smul_mul,trace_smul,smul_eq_mul]

end AiMath.Quantum
