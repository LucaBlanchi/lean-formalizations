module

public import Proofs.PaleyZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}
variable {α : Type} {L : Filter α} {l : α → ℕ} {n X : α → ℝ}

theorem n_limit (hl : Tendsto l L atTop) :
    Tendsto (fun i => (orderAt (l i):ℝ)) L atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono _ hl
  intro i
  exact le_trans (Nat.lt_two_pow_self (n:=l i)).le (Nat.le_mul_of_pos_left _ (by decide))

theorem shrink_limit (hn : Tendsto n L atTop) (hx : Tendsto X L (𝓝 x)) :
    Tendsto (fun i => shrink (n i) (X i)) L (𝓝 1) := by
  simpa only [shrink,div_eq_mul_inv,mul_zero,sub_zero,Function.comp_apply] using
    (hx.mul (tendsto_inv_atTop_zero.comp hn)).const_sub 1

theorem amplify_limit (hn : Tendsto n L atTop) (hx : Tendsto X L (𝓝 x)) :
    Tendsto (fun i => amplify (n i) (X i)) L (𝓝 x) := by
  simpa only [amplify,div_one] using! hx.div (shrink_limit hn hx) one_ne_zero

theorem log_squeeze {n : ℝ} (hn : 0 < n) (hu : 0 < shrink n x) :
    -amplify n x ≤ n*Real.log (shrink n x) ∧ n*Real.log (shrink n x) ≤ -x := by
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at he
  constructor
  · have hh : amplify n x = n*((shrink n x)⁻¹-1) := by
      rw [amplify]
      field_simp
      unfold shrink
      field_simp
      ring
    rw [hh]
    linarith [mul_le_mul_of_nonneg_left he hn.le]
  have hg := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hn.le
  exact hg.trans_eq (by rw [shrink,sub_right_comm,sub_self,zero_sub,mul_neg,mul_div_cancel₀ _ hn.ne'])

theorem log_limit (hn : Tendsto n L atTop) (hx : Tendsto X L (𝓝 x)) :
    Tendsto (fun i => n i * Real.log (shrink (n i) (X i))) L (𝓝 (-x)) := by
  have hh : ∀ᶠ i in L, -amplify (n i) (X i) ≤ n i * Real.log (shrink (n i) (X i)) ∧
      n i * Real.log (shrink (n i) (X i)) ≤ -X i := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      (shrink_limit hn hx).eventually (lt_mem_nhds zero_lt_one)] with i hi hu
    exact log_squeeze hi hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (amplify_limit hn hx).neg hx.neg (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

theorem D_cont (s : ℝ) : Continuous (D s) := by unfold D u;fun_prop
theorem D'_cont (s : ℝ) : Continuous (D' s) := by unfold D' u;fun_prop

theorem finite_limit (m : Option ℕ) (hs : 0 ≤ s)
    (hn : Tendsto n L atTop) (hx : Tendsto X L (𝓝 x)) (h : x ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun i => finiteLog m s (n i) (X i)) L (𝓝 (B m s x)) := by
  have hd := D_pos hs (Set.Ioo_subset_Icc_self h)
  have he := ((D_cont s).continuousAt.log hd.ne').tendsto.comp (amplify_limit hn hx)
  have hg := (Bias.rational_deriv m h.2).continuousAt.tendsto.comp hx
  convert! hg.sub (((log_limit hn hx).add he).div_const 2) using 2
  unfold B;ring

theorem finite_slope_limit (m : Option ℕ) (hs : 0 ≤ s)
    (hn : Tendsto n L atTop) (hx : Tendsto X L (𝓝 x)) (h : x ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun i => finiteSlope m s (n i) (X i)) L (𝓝 (B' m s x)) := by
  have hd := D_pos hs (Set.Ioo_subset_Icc_self h)
  have he := (D_cont s).continuousAt.tendsto.comp (amplify_limit hn hx)
  have he' := (D'_cont s).continuousAt.tendsto.comp (amplify_limit hn hx)
  have hc : ContinuousAt (Bias.slopeTerm m) x := by
    unfold Bias.slopeTerm;fun_prop (disch := exact pow_ne_zero _ (sub_pos.mpr h.2).ne')
  have hh := (shrink_limit hn hx).inv₀ one_ne_zero
  have ht := ((shrink_limit hn hx).pow 2).inv₀ (by norm_num)
  convert! (hc.tendsto.comp hx).sub
    ((hh.neg.add ((he'.div he hd.ne').mul ht)).div_const 2) using 2
  unfold B';ring


end Paley

end ManovaMoments
