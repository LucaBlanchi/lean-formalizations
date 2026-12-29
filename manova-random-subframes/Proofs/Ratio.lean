module

public import Proofs.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p e ρ t x : ℝ}

theorem snr_benchmark (hg : 0 < γ) (hb : Benchmark γ p ρ e) : snr γ p e = ρ := by
  have h2 := sub_pos.mpr ((div_lt_one hg).mpr hb.2.2.1)
  rw [snr,hb.2.2.2,mul_assoc,mul_div_cancel_right₀ _ (mul_pos h2 (sub_pos.mpr hb.2.1)).ne']

theorem benchmark_strict (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (ht : t < ρ) (hr : 0 < ρ) (hb : Benchmark γ p ρ e) (hc : Benchmark γ p t x) : x < e := by
  have hh : x*(1-p*x) < ρ*(1-p*x/γ)*(1-x) := by
    rw [hc.2.2.2]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right ht (sub_pos.mpr ((div_lt_one hg).mpr hc.2.2.1))) (sub_pos.mpr hc.2.1)
  exact (benchmark_mono hg hp hq hr hc.2.1 hb hh.le).lt_of_ne (by rintro rfl;linarith [hb.2.2.2])

theorem snr_strict (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (h1 : e < 1) (h2 : p*e < γ) (hx : 0 ≤ x) (hxe : x < e) :
    snr γ p x < snr γ p e := by
  have h3 := sub_pos.mpr ((div_lt_one hg).mpr h2)
  have he := sub_pos.mpr h1
  have h4 := sub_pos.mpr ((div_lt_one hg).mpr ((mul_lt_mul_of_pos_left hxe hp).trans h2))
  have hh : x*(1-p*x)*(1-e) < e*(1-p*e)*(1-x) := by
    linarith [mul_pos (sub_pos.mpr hxe)
      (add_pos (sub_pos.mpr hq) (mul_pos hp (mul_pos (sub_pos.mpr (hxe.trans h1)) he)))]
  rw [snr,snr,div_lt_div_iff₀ (mul_pos h4 (sub_pos.mpr (hxe.trans h1))) (mul_pos h3 he)]
  have hi := mul_lt_mul_of_pos_right hh h3
  have hg' : 1-p*e/γ ≤ 1-p*x/γ := by gcongr
  have hev : 0 < e := hx.trans_lt hxe
  have hh' : 0 < 1-p*e := by nlinarith
  linarith only [hi,mul_le_mul_of_nonneg_left hg'
    (mul_pos (mul_pos hev hh') (sub_pos.mpr (hxe.trans h1))).le]

def capGap (γ p ρ e : ℝ) (F : Matrix κ ι ℂ) := logLaw γ p e - capacity p F ρ
def mmseGap (p ρ e : ℝ) (F : Matrix κ ι ℂ) :=
  erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)

theorem ratio [Nonempty ι] (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1)
    (hg : 0 < γ) (hr : 0 < ρ) (ht : t < ρ)
    (hb : Benchmark γ p ρ e) (hc : Benchmark γ p t x) :
    ∃ r y, t < r ∧ r < ρ ∧ Benchmark γ p r y ∧
      (capGap γ p ρ e F - capGap γ p t x F)*r = (ρ-t)*mmseGap p r y F := by
  let f (z : ℝ) := logLaw γ p z - capacity p F (snr γ p z)
  let d (z : ℝ) := logSlope γ p z - marginal p F (snr γ p z)*snrSlope γ p z
  have hxe := benchmark_strict hg hp hq ht hr hb hc
  have hh (z : ℝ) (hz : z ∈ Set.Icc x e) :
      z < 1 ∧ p*z < γ ∧ 0 < 1-p*z/γ ∧ 0 < 1-p*z := by
    have hu := hz.2.trans_lt hb.2.1
    have hv := (mul_le_mul_of_nonneg_left hz.2 hp.le).trans_lt hb.2.2.1
    exact ⟨hu,hv,sub_pos.mpr ((div_lt_one hg).mpr hv),sub_pos.mpr (by nlinarith)⟩
  have hd (z : ℝ) (hz : z ∈ Set.Icc x e) : HasDerivAt f (d z) z := by
    obtain ⟨h1,_,h2,h3⟩ := hh _ hz
    have hs : 0 ≤ snr γ p z :=
      div_nonneg (mul_nonneg (hc.1.trans hz.1) h3.le) (mul_nonneg h2.le (sub_pos.mpr h1).le)
    exact (log_deriv hg hp h1 h2 h3).sub ((capacity_deriv F p _ hs).comp z (snr_deriv h1 h2))
  have hd' (z : ℝ) (hz : z ∈ Set.Icc x e) :=
    snr_deriv (hh z hz).1 (hh z hz).2.2.1
  obtain ⟨z,hz,hz'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f d hxe
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Set.Ioo_subset_Icc_self hz)) (snr γ p) (snrSlope γ p)
    (fun z hz => (hd' z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd' z (Set.Ioo_subset_Icc_self hz))
  have hpos := hc.1.trans_lt hz.1
  obtain ⟨h1,h2,h3,h4⟩ := hh z (Set.Ioo_subset_Icc_self hz)
  have ha := snr_strict hg hp hq h1 h2 hc.1 hz.1
  have hu := snr_strict hg hp hq hb.2.1 hb.2.2.1 hpos.le hz.2
  unfold f d at hz'
  rw [snr_benchmark hg hb,snr_benchmark hg hc] at hz'
  rw [snr_benchmark hg hc] at ha
  rw [snr_benchmark hg hb] at hu
  have hs : 0 < snr γ p z := div_pos (mul_pos hpos h4) (mul_pos h3 (sub_pos.mpr h1))
  refine ⟨snr γ p z,z,ha,hu,⟨hpos.le,h1,h2,?_⟩,?_⟩
  · rw [snr,mul_assoc,div_mul_cancel₀ _ (mul_pos h3 (sub_pos.mpr h1)).ne']
  rw [mmseGap,erasure_eq _ hp,←gain_average F p _ hp hs.le,capGap,capGap]
  apply mul_right_cancel₀ (snr_monotone hg hq hpos h1 h3 h4).ne'
  linarith only [congrArg (fun w => w*snr γ p z) hz',
    congrArg (fun w => (ρ-t)*w) (log_identity hg h1 h3 h4)]

end ManovaMoments
