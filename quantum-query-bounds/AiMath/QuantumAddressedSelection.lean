module

public import AiMath.QuantumAddressedParameterBounds

@[expose] public section

namespace AiMath.Quantum
open Filter Topology
set_option maxHeartbeats 1000000

noncomputable def addressedDataBits (n : ℕ) : ℕ := n-addressedAddressBits n
noncomputable def addressedQueryCap (n q : ℕ) : ℕ :=
  ⌈3*(addressedDataBits n:ℝ)*addressedInclusion (addressedLogTail n q)+20*Real.log (n:ℝ)⌉₊

structure AddressedParameters (n q : ℕ) : Prop where
  large : 16 ≤ n
  address_pos : 0 < addressedAddressBits n
  address_le : addressedAddressBits n ≤ n
  inclusion_pos : 0 < addressedInclusion (addressedLogTail n q)
  inclusion_le : addressedInclusion (addressedLogTail n q) ≤ 1/4
  accuracy_le : 1/(n:ℝ)^3 ≤ addressedInclusion (addressedLogTail n q)
  size_product : 20*Real.log (n:ℝ) ≤
    (addressedDataBits n:ℝ)*addressedInclusion (addressedLogTail n q)

theorem addressed_parameters_eventually (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop,q n<n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, AddressedParameters n (q n) := by
  have hL := addressed_logTail_tendsto q hq hg
  have hp := addressed_inclusion_tendsto hL
  have hm := addressed_addressBits_ratio_tendsto
  filter_upwards [hq,eventually_ge_atTop 16,hL.eventually (eventually_ge_atTop (Real.exp 1)),
    hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hnlarge hnL hnp hnm
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast hnlarge
  have hn0 : (0:ℝ)<n := by linarith
  have hL0 : 0 < addressedLogTail n (q n) := (Real.exp_pos 1).trans_le hnL
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hLn : addressedLogTail n (q n) ≤ n :=
    (addressed_logTail_upper n (q n) hn).trans
      (by have h := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg n); simpa only [mul_one] using h)
  have hNexp : Real.exp 1 ≤ n := hnL.trans hLn
  have hlogL : 1 ≤ Real.log (addressedLogTail n (q n)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hnL
    simpa only [Real.log_exp] using h
  have hlogn : 1 ≤ Real.log (n:ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNexp
    simpa only [Real.log_exp] using h
  have hmin : 100*Real.log (n:ℝ)/(n:ℝ) ≤ addressedInclusion (addressedLogTail n (q n)) := by
    have h := Real.log_div_self_antitoneOn hnL hNexp hLn
    dsimp only [addressedInclusion]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤100)
  have haddrR : (addressedAddressBits n:ℝ) < (n:ℝ)/2 :=
    by simpa only [div_eq_mul_inv,mul_comm,one_mul] using (div_lt_iff₀ hn0).mp hnm
  have haddrle : addressedAddressBits n ≤ n := by exact_mod_cast (show (addressedAddressBits n:ℝ) ≤ n by linarith)
  have hk : (n:ℝ)/2 ≤ (addressedDataBits n:ℝ) := by
    rw [addressedDataBits,Nat.cast_sub haddrle]
    linarith
  have hpos : 0 < addressedInclusion (addressedLogTail n (q n)) := by
    dsimp only [addressedInclusion]
    positivity
  refine ⟨hnlarge,?_,haddrle,hpos,hnp.le,?_,?_⟩
  · have harg : 0 < 9*Real.log (n:ℝ)/Real.log 2 := by
      apply div_pos (by linarith) (Real.log_pos (by norm_num))
    have hc := Nat.le_ceil (9*Real.log (n:ℝ)/Real.log 2)
    have ha : (0:ℝ) < addressedAddressBits n := harg.trans_le hc
    exact_mod_cast ha
  · have hn3 : (n:ℝ) ≤ (n:ℝ)^3 := by
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ)≤(n:ℝ)^2 by nlinarith) hn0.le
      nlinarith
    have h1 : 1/(n:ℝ)^3 ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn0 hn3
    have h2 : 1/(n:ℝ) ≤ 100*Real.log (n:ℝ)/(n:ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn0.le
    exact h1.trans (h2.trans hmin)
  · have h := mul_le_mul hk hmin (by positivity : 0≤100*Real.log (n:ℝ)/(n:ℝ))
      (Nat.cast_nonneg (addressedDataBits n))
    have he : (n:ℝ)/2*(100*Real.log (n:ℝ)/(n:ℝ)) = 50*Real.log (n:ℝ) := by field_simp; ring
    rw [he] at h
    linarith

/-- The good table is obtained at every sufficiently large dimension. -/
theorem addressed_tables_exist (n q : ℕ) (h : AddressedParameters n q) :
    ∃ v : Cube (addressedAddressBits n) → Cube (addressedDataBits n),
      Function.Injective v ∧
      (∀ a, realBitCount (v a) <
        3*(addressedDataBits n:ℝ)*addressedInclusion (addressedLogTail n q)+20*Real.log (n:ℝ)) ∧
      ∀ S : Finset (Fin (addressedDataBits n)),
        |(∑ a, walsh S (v a))/Fintype.card (Cube (addressedAddressBits n))-
          (1-2*addressedInclusion (addressedLogTail n q))^S.card| < 1/(n:ℝ)^3 := by
  obtain ⟨hlo,hhi⟩ := addressed_addressCount_bounds n (by have := h.large; omega)
  apply addressed_sampling_exists h.inclusion_pos.le (by linarith [h.inclusion_le]) (by positivity)
  apply addressed_finite_failure_budget n (addressedAddressBits n) (addressedDataBits n)
    h.large (Nat.sub_le _ _) h.inclusion_pos.le (by linarith [h.inclusion_le]) hlo hhi h.size_product

#print axioms addressed_tables_exist
end AiMath.Quantum
