module

public import AiMath.QuantumTailModerateDeviation
public import AiMath.QuantumTailLargeDeviation

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

noncomputable def moderateBudget (b : ℝ) (L : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌊(n:ℝ)/2+b*Real.sqrt ((n:ℝ)*L n)⌋₊

theorem moderateBudget_normalized_tendsto {b : ℝ} (hb : 0≤b) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n : ℕ => ((moderateBudget b L n:ℝ)-(n:ℝ)/2)/
      Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hP := hN.atTop_mul_atTop₀ hL
  have hI : Tendsto (fun n : ℕ => (Real.sqrt ((n:ℝ)*L n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hP)
  have hlo : Tendsto (fun n : ℕ => b-(Real.sqrt ((n:ℝ)*L n))⁻¹) atTop (𝓝 b) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hI
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0] with n hn hLn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hr : 0<Real.sqrt ((n:ℝ)*L n) := Real.sqrt_pos.mpr (mul_pos hnR hLn)
    have hf := Nat.lt_floor_add_one ((n:ℝ)/2+b*Real.sqrt ((n:ℝ)*L n))
    apply (le_div_iff₀ hr).mpr
    have he : (b-(Real.sqrt ((n:ℝ)*L n))⁻¹)*Real.sqrt ((n:ℝ)*L n) =
        b*Real.sqrt ((n:ℝ)*L n)-1 := by field_simp <;> ring
    rw [he]
    change b*Real.sqrt ((n:ℝ)*L n)-1≤
      (⌊(n:ℝ)/2+b*Real.sqrt ((n:ℝ)*L n)⌋₊:ℝ)-(n:ℝ)/2
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0] with n hn hLn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hr : 0<Real.sqrt ((n:ℝ)*L n) := Real.sqrt_pos.mpr (mul_pos hnR hLn)
    have ht : 0≤(n:ℝ)/2+b*Real.sqrt ((n:ℝ)*L n) := by positivity
    have hf := Nat.floor_le ht
    apply (div_le_iff₀ hr).mpr
    change (⌊(n:ℝ)/2+b*Real.sqrt ((n:ℝ)*L n)⌋₊:ℝ)-(n:ℝ)/2≤
      b*Real.sqrt ((n:ℝ)*L n)
    linarith

theorem binomialTail_moderate_budget {b : ℝ} (hb : 0<b) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (binomialTail n (moderateBudget b L n))/L n)
      atTop (𝓝 (-2*b^2)) :=
  binomialTail_moderate_deviation (moderateBudget b L) L hb hL hL0
    (moderateBudget_normalized_tendsto hb.le L hL)

theorem linearBudget_fraction_tendsto {s : ℝ} (hs : 0≤s) :
    Tendsto (fun n : ℕ => (⌊s*(n:ℝ)⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 s) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hI : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hlo : Tendsto (fun n : ℕ => s-(n:ℝ)⁻¹) atTop (𝓝 s) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hI
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hf := Nat.lt_floor_add_one (s*(n:ℝ))
    apply (le_div_iff₀ hnR).mpr
    have he : (s-(n:ℝ)⁻¹)*(n:ℝ)=s*(n:ℝ)-1 := by field_simp <;> ring
    rw [he]
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hf := Nat.floor_le (show 0≤s*(n:ℝ) by positivity)
    apply (div_le_iff₀ hnR).mpr
    exact hf

theorem binomialTail_linear_budget {s : ℝ} (hs : 1/2<s) (hs1 : s<1) :
    Tendsto (fun n : ℕ => Real.log (binomialTail n ⌊s*(n:ℝ)⌋₊)/(n:ℝ))
      atTop (𝓝 (-binomialRate s)) :=
  binomialTail_large_deviation (fun n => ⌊s*(n:ℝ)⌋₊) hs hs1
    (linearBudget_fraction_tendsto (by linarith))

#print axioms binomialTail_moderate_budget
#print axioms binomialTail_linear_budget
end AiMath.Quantum
