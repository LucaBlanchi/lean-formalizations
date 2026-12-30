module

public import Proofs.FlowSafe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

theorem real_tilt {v : ℝ} (hg : Density γ) (hp : Density p) (hq : p < 1)
    (hv : 0 ≤ v) (hc : 2 ≤ C) (hl : 1/C ≤ left γ p v) (hr : 1/C ≤ right γ p v)
    (hs : s ∈ Set.Icc (0:ℝ) p) (d : Bool) :
    ‖tiltBit γ s (time p v s) d‖ ≤ 1 - scale γ/C := by
  let t := track p 1 s * v
  have hh : 0 < 1-s := sub_pos.mpr (hs.2.trans_lt hq)
  have he : 0 < 1-p := sub_pos.mpr hq
  have ht : 0 ≤ t := by unfold t track;positivity
  have ht' : t ≤ v := by
    unfold t track
    exact mul_le_of_le_one_left hv (by rw [one_mul,div_le_one hh];linarith [hs.2])
  have htq : (1-s)*t=(1-p)*v := by unfold t track;field_simp
  have hl' : 1/C ≤ left γ s t := by
    refine hl.trans ?_
    unfold left
    have := hs.1
    have := hs.2
    have := sub_nonneg.mpr hg.2
    have := hp.1
    gcongr
  have hr' : 1/C ≤ right γ s t := by
    rwa [right,mul_assoc,htq,←mul_assoc]
  have hl1 : left γ s t ≤ 1 := by
    have := hs.1;have := sub_nonneg.mpr hg.2
    unfold left;exact sub_le_self _ (by positivity)
  have hr1 : right γ s t ≤ 1 := by
    have := hg.1
    unfold right;exact sub_le_self _ (by positivity)
  have hc' : 0<C := by linarith
  have hg1 := hg.1
  have hg2 := sub_nonneg.mpr hg.2
  have h1 : scale γ/C ≤ 2*γ*left γ s t := by
    calc
      _ = 2*γ*((1-γ)*(1/C)) := by unfold scale;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (by positivity) (sub_le_self 1 hg1)).trans hl') (by positivity)
  have h2 : scale γ/C ≤ 2*(1-γ)*right γ s t := by
    calc
      _ = 2*(1-γ)*(γ*(1/C)) := by unfold scale;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (by positivity) hg.2).trans hr') (by positivity)
  have hx : tiltBit γ s (time p v s) d =
      ((2*γ-1+scale γ*t*Bias.coin s d:ℝ):ℂ) := by
    rw [tiltBit,←coin_cast,time]
    unfold t;push_cast;ring
  rw [hx,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have h3 := mul_le_of_le_one_right hg1 hl1
  have h4 := mul_le_of_le_one_right hg2 hr1
  unfold left at h1 h3
  unfold right at h2 h4
  unfold scale at *
  cases d <;> simp only [Bias.coin,↓reduceIte,Bool.false_eq_true] <;> constructor <;>
    linarith only [h1,h2,h3,h4]


end Flow

end ManovaMoments
