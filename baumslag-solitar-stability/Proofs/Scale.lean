module
public import Proofs.Correction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical

open Real Filter Topology

theorem size_choice (Q δ : ℝ) (hq : 2 ≤ Q) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ n : ℕ, 4 ≤ n ∧ Even n ∧ Q / (Q^n-1) ≤ δ ∧
      (n:ℝ)*log Q ≤ log (1/δ)+6*log Q := by
  let k := ⌈log (1/δ) / (2*log Q)⌉₊
  have p := log_pos (show 1 < Q by linarith)
  have pd : 0 < log (1/δ) := log_pos ((one_lt_div h0).mpr h1)
  have l : log (1/δ) ≤ k*(2*log Q) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have u : (k : ℝ) < log (1/δ) / (2*log Q) + 1 := Nat.ceil_lt_add_one (by positivity)
  have up : ((k:ℝ)-1)*(2*log Q) < log (1/δ) :=
    (lt_div_iff₀ (by positivity)).mp (by linarith)
  refine ⟨4+2*k,by omega,⟨2+k,by omega⟩,?_,by push_cast; linarith⟩
  have hb : 1/δ ≤ Q^(2*k) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]; push_cast; linarith
  have he := (div_le_iff₀ h0).mp hb
  have hh : Q+1 ≤ δ*Q^(4+2*k) := by
    have q4 : Q+1 ≤ Q^4 := by nlinarith [show Q^2 ≤ Q^4 by exact pow_le_pow_right₀ (by linarith) (by decide)]
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Q^4)]
  apply (div_le_iff₀ (by nlinarith)).mpr
  linarith

theorem lower_scale (Q b : ℝ) (hq : 2 ≤ Q) (hb : b < log Q/4) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ n : ℕ, 4 ≤ n ∧ Even n ∧ Q/(Q^n-1) ≤ δ ∧
      b * (4*n+4) ≤ log (1/δ) ∧ 0 < log (1/δ) := by
  have hl : Tendsto (fun δ : ℝ => log (1/δ)) (𝓝[>] 0) atTop := by
    simpa [Function.comp_def,one_div] using tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have p := log_pos (show 1 < Q by linarith)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hl.eventually (eventually_ge_atTop (28*b*log Q / (log Q - 4*b)))] with δ h0 h1 hh
  obtain ⟨n,hn,he,l,u⟩ := size_choice Q δ hq h0 h1
  have a := (div_le_iff₀ (by linarith : 0 < log Q - 4*b)).mp hh
  have d := log_pos ((one_lt_div (show 0 < δ from h0)).mpr (show δ < 1 from h1))
  refine ⟨n,hn,he,l,?_,d⟩
  by_cases hb0 : b ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hb0 (by positivity)).trans d.le
  apply le_of_mul_le_mul_right _ p
  linarith [mul_le_mul_of_nonneg_left u (le_of_not_ge hb0)]

end BSStability
