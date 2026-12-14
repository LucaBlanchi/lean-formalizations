module

public import AiMath.QuantumAddressedSelection

@[expose] public section

namespace AiMath.Quantum
open Filter Topology
set_option maxHeartbeats 1000000

/-- The selected table uses at most 2n^10 stored data bits. -/
theorem addressed_description_bound (n : ℕ) (hn : 0<n) :
    (2:ℝ)^(addressedAddressBits n)*(addressedDataBits n:ℝ) ≤ 2*(n:ℝ)^10 := by
  have hM := (addressed_addressCount_bounds n hn).2
  have hk : (addressedDataBits n:ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (addressedAddressBits n)
  apply (mul_le_mul hM hk (Nat.cast_nonneg _) (by positivity)).trans_eq
  ring

/-- An explicit finite form of O(n log L/L + log n), with no asymptotic constants hidden. -/
theorem addressed_queryCost_bound (n q : ℕ) (h : AddressedParameters n q) :
    ((addressedAddressBits n+addressedQueryCap n q:ℕ):ℝ) ≤
      3*(n:ℝ)*addressedInclusion (addressedLogTail n q)+
        (20+9/Real.log 2)*Real.log (n:ℝ)+2 := by
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast h.large
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have haddr := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤9) hlog) hlog2.le)).le
  have hp0 := h.inclusion_pos
  have hcap := (Nat.ceil_lt_add_one (show 0 ≤ 3*(addressedDataBits n:ℝ)*addressedInclusion (addressedLogTail n q)+20*Real.log (n:ℝ) by positivity)).le
  have hk : (addressedDataBits n:ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (addressedAddressBits n)
  have hh := mul_le_mul_of_nonneg_right hk h.inclusion_pos.le
  simp only [Nat.cast_add,addressedAddressBits,addressedQueryCap]
  have he : 9*Real.log (n:ℝ)/Real.log 2 = (9/Real.log 2)*Real.log (n:ℝ) := by ring
  rw [he] at haddr ⊢
  linarith

/-- The exact adaptive algorithm uses o(n) queries for every small-tail budget sequence. -/
theorem addressed_queryCost_ratio_tendsto (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop,q n<n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((addressedAddressBits n+addressedQueryCap n (q n):ℕ):ℝ)/(n:ℝ))
      atTop (𝓝 0) := by
  have hp := addressed_inclusion_tendsto (addressed_logTail_tendsto q hq hg)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hi := hn.inv_tendsto_atTop
  have hu : Tendsto (fun n => 3*addressedInclusion (addressedLogTail n (q n))+
      (20+9/Real.log 2)*(Real.log (n:ℝ)/(n:ℝ))+2*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero,Function.comp_apply,id_eq,Pi.inv_apply] using
      ((hp.const_mul 3).add (hl.const_mul (20+9/Real.log 2))).add (hi.const_mul 2)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hu
  filter_upwards [addressed_parameters_eventually q hq hg] with n h
  have hn0 : (0:ℝ)<n := by
    have hh : (16:ℝ)≤n := by exact_mod_cast h.large
    linarith
  apply (div_le_iff₀ hn0).mpr
  apply (addressed_queryCost_bound n (q n) h).trans_eq
  field_simp

/-- The exponentially small-tail regime permits a logarithmic exact adaptive cost. -/
theorem addressed_queryCost_log_bound (n q : ℕ) (h : AddressedParameters n q)
    {c : ℝ} (hc : 0<c) (hLlower : c*(n:ℝ) ≤ addressedLogTail n q)
    (hLupper : addressedLogTail n q ≤ n) :
    ((addressedAddressBits n+addressedQueryCap n q:ℕ):ℝ) ≤
      (300/c+22+9/Real.log 2)*Real.log (n:ℝ) := by
  have hnR : (16:ℝ)≤n := by exact_mod_cast h.large
  have hn0 : (0:ℝ)<n := by linarith
  have hL0 : 0<addressedLogTail n q := (mul_pos hc hn0).trans_le hLlower
  have hnexp : Real.exp 1 ≤ n := by linarith [Real.exp_one_lt_three]
  have hlogn : 1 ≤ Real.log (n:ℝ) := by
    have hh := Real.log_le_log (Real.exp_pos 1) hnexp
    simpa only [Real.log_exp] using hh
  have hlog : Real.log (addressedLogTail n q) ≤ Real.log (n:ℝ) := Real.log_le_log hL0 hLupper
  have hr : (n:ℝ)/addressedLogTail n q ≤ 1/c :=
    (div_le_div_iff₀ hL0 hc).mpr (by simpa only [one_mul,mul_comm] using hLlower)
  have hp : (n:ℝ)*addressedInclusion (addressedLogTail n q) ≤ (100/c)*Real.log (n:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog (show 0≤100*((n:ℝ)/addressedLogTail n q) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤100)) (by linarith : 0≤Real.log (n:ℝ))
    dsimp only [addressedInclusion]
    calc
      _ = 100*((n:ℝ)/addressedLogTail n q)*Real.log (addressedLogTail n q) := by ring
      _ ≤ 100*((n:ℝ)/addressedLogTail n q)*Real.log (n:ℝ) := h1
      _ ≤ _ := by simpa only [mul_one_div] using h2
  have hb := addressed_queryCost_bound n q h
  have he : 3*(100/c) = 300/c := by ring
  nlinarith

/-- The extra upper condition on L is automatic in the small-tail regime. -/
theorem addressed_queryCost_log_bound_of_lt (n q : ℕ) (h : AddressedParameters n q)
    (hq : q<n) {c : ℝ} (hc : 0<c) (hLlower : c*(n:ℝ) ≤ addressedLogTail n q) :
    ((addressedAddressBits n+addressedQueryCap n q:ℕ):ℝ) ≤
      (300/c+22+9/Real.log 2)*Real.log (n:ℝ) := by
  apply addressed_queryCost_log_bound n q h hc hLlower
  apply (addressed_logTail_upper n q hq).trans
  have hlog : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)

#print axioms addressed_queryCost_log_bound
#print axioms addressed_queryCost_ratio_tendsto
end AiMath.Quantum
