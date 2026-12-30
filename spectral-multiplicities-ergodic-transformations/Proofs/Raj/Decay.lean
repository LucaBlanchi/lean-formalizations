module
public import Proofs.Raj.Deviation

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {N : ℕ} {e : ℝ}

lemma decay (m : ℕ) (he : 0 < e) :
    Tendsto (fun N : ℕ => (2 * (N:ℝ)^m + 1) * (4 * Real.exp (-(e^2/2)*N)))
      atTop (𝓝 0) := by
  have pow (k : ℕ) : Tendsto (fun N : ℕ => (N:ℝ)^k * Real.exp (-(e^2/2)*N))
      atTop (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv,← Real.exp_neg,neg_mul] using
      (isLittleO_pow_exp_pos_mul_atTop k (show 0 < e^2/2 by positivity)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((pow m).const_mul 8).add ((pow 0).const_mul 4)
  simp only [pow_zero,mul_zero,add_zero,one_mul] at h
  exact h.congr (fun _ => by ring)

def bad (μ : Measure Torus) (N m : ℕ) (e : ℝ) :=
  ⋃ n ∈ Icc (-((N^m : ℕ):ℤ)) ((N^m : ℕ):ℤ),
    {s : Fin N → Torus | ‖coeff μ n‖ + 2*e < ‖emp s n‖}

lemma bad_le (m : ℕ) (hN : 0 < N) (he : 0 < e) :
    (iid μ N).real (bad μ N m e) ≤ (2 * (N:ℝ)^m + 1) * (4 * Real.exp (-(e^2/2)*N)) := by
  let S := Icc (-((N^m : ℕ):ℤ)) ((N^m : ℕ):ℤ)
  apply (measureReal_biUnion_finset_le S _).trans
  apply (sum_le_sum (fun n _ => dev (μ:=μ) n hN he)).trans
  have c : S.card = 2*N^m+1 := by rw [show S = _ from rfl, Int.card_Icc]; omega
  simp [c]

omit [IsProbabilityMeasure μ] in
lemma high (k : ℕ) (s : Fin N → Torus) (hN : 0 < N) (he : 1/(N:ℝ) ≤ e)
    (hb : s ∉ bad μ N (2*(k+1)+1) e) (n : ℤ) :
    ‖coeff (smooth s ((N:ℝ)^(k+1))⁻¹) n‖ ≤ ‖coeff μ n‖ + 2*e := by
  have hr : ((N:ℝ)^(k+1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN))
  by_cases hn : |n| ≤ ((N^(2*(k+1)+1) : ℕ):ℤ)
  · apply (coeff_low _ (by positivity) hr _).trans
    by_contra! h
    exact hb (Set.mem_iUnion₂.mpr ⟨n,mem_Icc.mpr (abs_le.mp hn),h⟩)
  push Not at hn
  have lt : (N:ℝ)^(2*(k+1)+1) < |(n:ℝ)| := by exact_mod_cast hn
  have hne : n ≠ 0 := by rintro rfl; simp at hn; exact hn.not_ge (by positivity)
  apply (coeff_high _ (by positivity) hr hne).trans
  apply le_trans _ (b := 1/(N:ℝ))
  · have := norm_nonneg (coeff μ n)
    have : 0 < 1/(N:ℝ) := by positivity
    linarith
  apply one_div_le_one_div_of_le (by positivity)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [pow_succ,mul_comm 2,pow_mul,mul_comm] at lt
  exact lt.le

end SpectralMultiplicity.Raj
