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

theorem bounded.ne (h : bounded C z) (hc : 0<C) : z≠0 :=
  norm_pos_iff.mp ((by positivity : 0 < 1/C).trans_le h.1)

theorem bounded.inv (h : bounded C z) (hc : 0<C) : bounded C z⁻¹ := by
  have hn := norm_pos_iff.mpr (h.ne hc)
  rw [bounded,norm_inv]
  exact ⟨one_div_le_one_div_of_le hn h.2 |>.trans_eq (one_div _),by
    rw [←one_div,div_le_iff₀ hn,mul_comm]
    exact (div_le_iff₀ hc).mp h.1⟩

theorem bounded.mono (h : bounded C z) (hc : 0<C) (hk : C ≤ K) : bounded K z :=
  ⟨(one_div_le_one_div_of_le hc hk).trans h.1,h.2.trans hk⟩

theorem ball (hz : ‖z‖ ≤ 1/2) : bounded 2 (1+z) := by
  have hh := norm_le_norm_sub_add (1:ℂ) (1+z)
  rw [sub_add_cancel_left,norm_neg,norm_one] at hh
  exact ⟨by linarith,(norm_add_le ..).trans (by rw [norm_one];linarith)⟩

theorem disk_first (hp : Density p) (hu : ‖u‖≤1/32) (he : ‖e‖≤2) :
    1+u*e≠0 ∧ bounded 2 (first p u e) ∧ bounded 2 (last p u e) := by
  have h1 : ‖u*e‖ ≤ 1/2 := by rw [norm_mul];nlinarith [norm_nonneg u,norm_nonneg e]
  have hh := ball h1
  have hp' : ‖(p:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1];exact hp.2
  have hq : ‖1-(p:ℂ)‖ ≤ 1 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hp.2)]; linarith [hp.1]
  have he' : ‖1-e‖ ≤ 3 := (norm_sub_le ..).trans (by rw [norm_one];linarith)
  refine ⟨hh.ne (by norm_num),ball ?_,ball ?_⟩
  · rw [norm_div,norm_mul,norm_mul]
    calc
      _ ≤ (1:ℝ)*(1/32)*3/(1/2) := by gcongr; exact hh.1
      _ ≤ _ := by norm_num
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (1:ℝ)*(1/32)*2 := by gcongr
    _ ≤ _ := by norm_num

theorem disk_tilt (hg : Density γ) (hs : Density s) (hz : ‖z‖ ≤ 1/2)
    (hc : 2 ≤ C) (d : Bool) : ‖tiltBit γ s z d‖ ≤ 1 - scale γ/C := by
  have he : |2*γ-1| ≤ 1-scale γ := by
    unfold scale;rw [abs_le]
    constructor <;> nlinarith [sq_nonneg γ,sq_nonneg (1-γ)]
  have hb : ‖bit s d‖ ≤ 1 := by
    rw [←coin_cast,Complex.norm_real,Real.norm_eq_abs,abs_le,Bias.coin]
    split <;> constructor <;> linarith [hs.1,hs.2]
  have hh := (scale_bounds hg).1
  have hv : scale γ/C ≤ scale γ/2 := by gcongr
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hh]
  linarith only [he,hv,mul_le_of_le_one_right (mul_nonneg hh (norm_nonneg z)) hb,
    mul_le_mul_of_nonneg_left hz hh]


end Flow

end ManovaMoments
