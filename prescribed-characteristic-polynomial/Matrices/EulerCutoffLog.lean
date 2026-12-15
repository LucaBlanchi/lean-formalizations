module

public import Matrices.EulerCutoffFinite
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Matrices
open Real Finset Filter
open scoped Topology
noncomputable section

 theorem euler_cutoff_log_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ X) →
      ∏ p ∈ S, (1-(p:ℝ)⁻¹)⁻¹ ≤ (2*log X)^6 := by
  let s : ℝ → ℝ := fun X => 1+(log X)⁻¹
  have hs : Tendsto s atTop (𝓝[>] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [s,add_zero,Function.comp_def] using
        (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_log_atTop))
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
      change 1 < 1+(log X)⁻¹
      linarith [inv_pos.mpr (log_pos hX)]
  have ht := tendsto_sub_mul_tsum_nat_rpow.comp hs
  have hb : ∀ᶠ X : ℝ in atTop,
      (s X-1) * (∑' n : ℕ, 1/(n:ℝ)^(s X)) < 2 :=
    ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [eventually_gt_atTop (1:ℝ),hb] with X hX hB S hS
  have hl : 0 < log X := log_pos hX
  have hsX : 1 < s X := by dsimp [s]; linarith [inv_pos.mpr hl]
  have hsum : (∑' n : ℕ, (n:ℝ)^(-(s X))) ≤ 2*log X := by
    have he : (∑' n : ℕ, 1/(n:ℝ)^(s X)) = ∑' n : ℕ, (n:ℝ)^(-(s X)) := by
      apply tsum_congr
      intro n
      rw [rpow_neg (Nat.cast_nonneg n),one_div]
    rw [he] at hB
    have hh : (∑' n : ℕ, (n:ℝ)^(-(s X))) < 2/(s X-1) :=
      (lt_div_iff₀ (sub_pos.mpr hsX)).mpr (by nlinarith)
    have he' : (2:ℝ)/(s X-1) = 2*log X := by dsimp [s]; field_simp; ring
    exact (hh.trans_eq he').le
  have hcut (p : ℕ) (hp : p ∈ S) : (p:ℝ)^(s X-1) ≤ 3 := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hS p hp).1.pos
    rw [rpow_def_of_pos hp0]
    have hlog : log (p:ℝ) ≤ log X := log_le_log hp0 (hS p hp).2
    have hh : log (p:ℝ) * (s X-1) ≤ 1 := by
      dsimp [s]
      have hi := mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hl.le)
      simpa only [add_sub_cancel_left,mul_inv_cancel₀ hl.ne'] using hi
    exact (exp_le_exp.mpr hh).trans exp_one_lt_three.le
  exact (finite_euler_cutoff_le hsX S (fun p hp => (hS p hp).1) hcut).trans
    (pow_le_pow_left₀ (tsum_nonneg fun n => rpow_nonneg (Nat.cast_nonneg n) _) hsum 6)

end
end Matrices
