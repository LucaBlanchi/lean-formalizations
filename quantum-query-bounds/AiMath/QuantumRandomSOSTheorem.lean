module

public import AiMath.QuantumRandomSOSFrame
public import AiMath.QuantumRandomSOSBudget
public import AiMath.QuantumMatrixChernoffTail

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix OdlyzkoPoonen Filter Topology

/-- Generic finite-dimensional probability bound for exact SOS on a random
Boolean truth table, with a chosen even trace-moment order. -/
theorem probability_not_exactSOSPair_projection_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (ht : R.transpose=R) (hr : R*R=R)
    (γ : ℝ) (hγ : 0≤γ) (hd : ∀ i, R i i=γ) (hγ16 : γ≤1/16) (p : ℕ) :
    uniformProbability (fun f : ι → Bool => ¬exactSOSPair (1-R) f) ≤
      2*(Fintype.card ι:ℝ)*(8*p*γ)^p := by
  have hA (i : ι) : (projectionFrameAtom R i).IsHermitian := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using
      projectionFrameAtom_transpose R ht i
  have hvar : (γ • (1:Matrix ι ι ℝ)-∑ i,(projectionFrameAtom R i)^2).PosSemidef := by
    simpa only [pow_two] using projectionFrameAtom_variance_bound R ht hr γ hγ hd
  have hb := signMatrixSum_quadratic_probability_le (projectionFrameAtom R) hA γ hγ hvar p
  have hbad : uniformProbability (fun f : ι → Bool => ¬levelFrameGood R f true) ≤
      uniformProbability (fun f : ι → Bool => ∃ y : ι → ℝ,
        (1/2:ℝ)*(y ⬝ᵥ y) < y ⬝ᵥ (signMatrixSum (projectionFrameAtom R) f *ᵥ y)) := by
    apply uniformProbability_mono
    intro f hf
    by_contra hn
    push Not at hn
    apply hf
    apply levelFrameGood_of_projectionSignMatrix R ht f
    intro y
    rw [projectionSignMatrix_sum]
    exact hn y
  apply (probability_not_exactSOSPair_le R ht hr (fun i => (hd i).trans_le hγ16)).trans
  have hh := mul_le_mul_of_nonneg_left (hbad.trans hb) (by norm_num : (0:ℝ)≤2)
  simpa only [mul_assoc] using hh

/-- At the printed budget the failure probability is bounded by an explicit
geometric sequence. This includes both complementary indicators. -/
theorem probability_not_exactSOS_random_budget_le (n : ℕ) (hn : 0<n) :
    uniformProbability (fun f : Cube n → Bool =>
      ¬exactSOSPair (cutoffMatrix n (randomSOSBudget n)) f) ≤ 2*(4/25:ℝ)^n := by
  let q := randomSOSBudget n
  let P := cutoffMatrix n q
  let R : Matrix (Cube n) (Cube n) ℝ := 1-P
  let γ := missingFraction n q
  have hγ : 0≤γ := missingFraction_nonneg _ _
  have hγ100 : γ≤1/(100*n) := missingFraction_randomSOSBudget_le n hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hγ16 : γ≤1/16 := by
    apply hγ100.trans
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<100*n) (by norm_num : (0:ℝ)<16)).mpr
    nlinarith
  have ht : R.transpose=R := by simp [R,P,(cutoffKernel_isSymm n q).eq]
  have hr : R*R=R := by
    dsimp [R,P]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,cutoffKernel_idempotent]
    abel
  have hd (x : Cube n) : R x x=γ := by
    have hh := retainedFraction_one_sub_missing n q
    have hh' : P x x=retainedFraction n q := cutoffKernel_diagonal n q x
    simp only [R,Matrix.sub_apply,Matrix.one_apply_eq]
    rw [hh',hh]
    ring
  have hb := probability_not_exactSOSPair_projection_le R ht hr γ hγ hd hγ16 n
  have hP : 1-R=P := by dsimp [R]; abel
  rw [hP] at hb
  apply hb.trans
  have h8 : 8*n*γ ≤ 2/25 := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<100*n)).mp hγ100
    nlinarith
  have hh := pow_le_pow_left₀ (by positivity : 0≤8*(n:ℝ)*γ) h8 n
  have hcard : (Fintype.card (Cube n):ℝ) = (2:ℝ)^n := by simp [Cube]
  rw [hcard]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0≤2*(2:ℝ)^n)).trans_eq
  rw [mul_assoc,← mul_pow]
  norm_num

/-- Unconditional exact random sum-of-squares representation at the budget
ceil(n/2+sqrt(n log(100n)/2)). -/
theorem random_exactSOS_probability_tendsto :
    Tendsto (fun n => uniformProbability (fun f : Cube n → Bool =>
      ¬exactSOSPair (cutoffMatrix n (randomSOSBudget n)) f)) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun n : ℕ => 2*(4/25:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤4/25)
        (by norm_num : (4/25:ℝ)<1)).const_mul 2
  apply squeeze_zero' (Eventually.of_forall (fun n => uniformProbability_nonneg _)) ?_ hgeom
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact probability_not_exactSOS_random_budget_le n hn

#print axioms random_exactSOS_probability_tendsto
end AiMath.Quantum
