module

public import Proofs.ManovaLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p γ ρ e : ℝ}

theorem log_capacity [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (hp : 0 < p) (hq : p < 1) (hg : 0 < γ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) : capacity p F ρ ≤ logLaw γ p e := by
  let f (x : ℝ) := logLaw γ p x - capacity p F (snr γ p x)
  let d (x : ℝ) := logSlope γ p x - marginal p F (snr γ p x)*snrSlope γ p x
  have hh (x : ℝ) (hx : x ∈ Set.Icc 0 e) :
      x < 1 ∧ p*x < γ ∧ 0 < 1-p*x/γ ∧ 0 < 1-p*x := by
    have hu := hx.2.trans_lt hb.2.1
    have hv := (mul_le_mul_of_nonneg_left hx.2 hp.le).trans_lt hb.2.2.1
    exact ⟨hu,hv,sub_pos.mpr ((div_lt_one hg).mpr hv),sub_pos.mpr (by nlinarith)⟩
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 e) : HasDerivAt f (d x) x := by
    obtain ⟨h1,_,h2,h3⟩ := hh _ hx
    have hs : 0 ≤ snr γ p x :=
      div_nonneg (mul_nonneg hx.1 h3.le) (mul_nonneg h2.le (sub_pos.mpr h1).le)
    exact (log_deriv hg hp h1 h2 h3).sub ((capacity_deriv F p _ hs).comp x (snr_deriv h1 h2))
  have hm : MonotoneOn f (Set.Icc 0 e) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 e)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hu := interior_subset hx
    have hpos : 0 < x := (show x ∈ Set.Ioo 0 e by rwa [interior_Icc] at hx).1
    obtain ⟨h1,hg',h2,h3⟩ := hh _ hu
    have hs : 0 < snr γ p x :=
      div_pos (mul_pos hpos h3) (mul_pos h2 (sub_pos.mpr h1))
    have hb' : Benchmark γ p (snr γ p x) x :=
      ⟨hpos.le,h1,hg',by rw [snr,mul_assoc,div_mul_cancel₀ _ (mul_pos h2 (sub_pos.mpr h1)).ne']⟩
    rw [(hd x hu).deriv]
    have h := mul_le_mul_of_nonneg_right (gain_benchmark F hp hq hg hs hγ he hb')
      (snr_monotone hg hq hpos h1 h2 h3).le
    apply nonneg_of_mul_nonneg_right _ hs
    unfold d
    linarith [log_identity hg h1 h2 h3]
  have hs : snr γ p e = ρ := by
    have h2 := (hh e (Set.right_mem_Icc.mpr hb.1)).2.2.1
    rw [snr,hb.2.2.2,mul_assoc,mul_div_cancel_right₀ _ (mul_pos h2 (sub_pos.mpr hb.2.1)).ne']
  have hu := hm (Set.left_mem_Icc.mpr hb.1) (Set.right_mem_Icc.mpr hb.1) hb.1
  unfold f at hu
  rw [hs,show snr γ p 0 = 0 by simp [snr],capacity_zero,show logLaw γ p 0 = 0 by simp [logLaw]] at hu
  linarith

end ManovaMoments
