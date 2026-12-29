module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical MeasureTheory Finset
open scoped RealInnerProductSpace

variable {H I Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Deterministic induction in place of iid sampling. Pick each translation
so that the sum of the cross terms of the squared norms is nonpositive. -/
lemma sum_reduction (f : I → Ω → H) (hi : ∀ i, Integrable (f i) μ)
    (hz : ∀ i, ∫ ω, f i ω ∂μ = 0) (hn : ∀ i ω, ‖f i ω‖ ≤ 1) (k : ℕ) :
    ∃ a : Fin k → Ω, (∑ i, ‖∑ j, f i (a j)‖^2) ≤ (k : ℝ) * Fintype.card I := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    let x (i : I) := ∑ j, f i (a j)
    have hfi (i : I) (_ : i ∈ (univ : Finset I)) :
        Integrable (fun ω => ⟪x i, f i ω⟫) μ := (hi i).const_inner (x i)
    obtain ⟨w, hw⟩ := exists_le_integral (integrable_finsetSum univ hfi)
    rw [integral_finsetSum univ hfi] at hw
    simp_rw [fun i => integral_inner (𝕜 := ℝ) (hi i) (x i), hz, inner_zero_right,
      Finset.sum_const_zero] at hw
    refine ⟨Fin.cons w a, ?_⟩
    have he (i : I) : ‖∑ j : Fin (k+1), f i (Fin.cons (α := fun _ => Ω) w a j)‖^2 =
        ‖x i‖^2 + 2 * ⟪x i, f i w⟫ + ‖f i w‖^2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [add_comm]
      exact norm_add_sq_real _ _
    have hb : (∑ i, ‖f i w‖^2) ≤ (Fintype.card I : ℝ) := by
      calc
        _ ≤ ∑ _ : I, (1 : ℝ) := sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hn i w)
        _ = _ := by simp
    simp_rw [he, sum_add_distrib, ← mul_sum, Nat.cast_succ]
    change (∑ i, ‖x i‖^2) ≤ _ at ha
    linarith

def average {k : ℕ} (f : Ω → H) (a : Fin k → Ω) :=
  (k : ℝ)⁻¹ • ∑ j, f (a j)

lemma sample (f : I → Ω → H) (hi : ∀ i, Integrable (f i) μ)
    (hz : ∀ i, ∫ ω, f i ω ∂μ = 0) (hn : ∀ i ω, ‖f i ω‖ ≤ 1)
    {k : ℕ} (hk : 0 < k) :
    ∃ a : Fin k → Ω, (∑ i, ‖average (f i) a‖^2) ≤ (Fintype.card I : ℝ) / k := by
  obtain ⟨a, ha⟩ := sum_reduction f hi hz hn k
  refine ⟨a, ?_⟩
  simp only [average, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k : (0 : ℝ) ≤ k)),
    mul_pow, ← mul_sum]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply (mul_le_mul_of_nonneg_left ha (sq_nonneg ((k : ℝ)⁻¹))).trans_eq
  field_simp

omit [CompleteSpace H] in
lemma correlation_bound {x y : H} {c : ℝ} (hx : ‖x‖^2 ≤ c) (hy : ‖y‖^2 ≤ c)
    (T : H →ₗᵢ[ℝ] H) : |⟪T x, y⟫| ≤ c := by
  apply (abs_real_inner_le_norm _ _).trans
  rw [T.norm_map]
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

/-- One sample controls all conditional norms and all centered correlations.
The error y is the invariant (centered) part, common to every translate. -/
theorem sampling_proof (f : I → Ω → H) (hi : ∀ i, Integrable (f i) μ)
    (hz : ∀ i, ∫ ω, f i ω ∂μ = 0) (hn : ∀ i ω, ‖f i ω‖ ≤ 1)
    (y : I → H) {η : ℝ} (hy : ∀ i, ‖y i‖ ≤ η) (ho : ∀ i ω, ⟪y i, f i ω⟫ = 0)
    {k : ℕ} (hk : 0 < k) :
    ∃ a : Fin k → Ω, (∑ i, ‖average (f i) a‖^2) ≤ (Fintype.card I : ℝ) / k ∧
      (∀ i, ‖y i + average (f i) a‖^2 ≤ η^2 + (Fintype.card I : ℝ) / k) ∧
      ∀ i j (T : H →ₗᵢ[ℝ] H),
        |⟪T (y i + average (f i) a), y j + average (f j) a⟫| ≤
          η^2 + (Fintype.card I : ℝ) / k := by
  obtain ⟨a, ha⟩ := sample f hi hz hn hk
  have he (i : I) : ‖y i + average (f i) a‖^2 ≤ η^2 + (Fintype.card I : ℝ) / k := by
    have ho' : ⟪y i, average (f i) a⟫ = 0 := by
      rw [average, real_inner_smul_right, inner_sum]
      simp [ho]
    rw [norm_add_sq_real, ho', mul_zero, add_zero]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hy i) 2)
      ((single_le_sum (f := fun j => ‖average (f j) a‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans ha)
  exact ⟨a, ha, he, fun i j => correlation_bound (he i) (he j)⟩

end SpectralMultiplicity
