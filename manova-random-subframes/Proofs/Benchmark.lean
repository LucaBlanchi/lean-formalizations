module

public import Proofs.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset Function

def Benchmark (γ p ρ e : ℝ) : Prop :=
  0 ≤ e ∧ e < 1 ∧ p*e < γ ∧ e*(1-p*e) = ρ*(1-p*e/γ)*(1-e)

theorem benchmark_mono {γ p ρ y v : ℝ} (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hr : 0 < ρ) (hy1 : y < 1) (hv : Benchmark γ p ρ v)
    (he : y*(1-p*y) ≤ ρ*(1-p*y/γ)*(1-y)) : y ≤ v := by
  by_contra! h
  have hdiv : ρ*(1-p*y/γ) < ρ*(1-p*v/γ) := by
    gcongr
  have hh : v*(1-p*v)*(1-y) < y*(1-p*y)*(1-v) := by
    have hu := mul_pos (sub_pos.mpr h) (add_pos (sub_pos.mpr hq)
      (mul_pos hp (mul_pos (sub_pos.mpr hy1) (sub_pos.mpr hv.2.1))))
    linarith
  rw [hv.2.2.2] at hh
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hy1))
      (sub_pos.mpr hv.2.1),mul_le_mul_of_nonneg_right he (sub_pos.mpr hv.2.1).le]

theorem benchmark_exists {γ p ρ : ℝ} (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hr : 0 < ρ) : ∃! e, Benchmark γ p ρ e := by
  let f (x : ℝ) := x*(1-p*x)-ρ*(1-p*x/γ)*(1-x)
  let t := min 1 (γ/p)
  have ht : 0 < t := lt_min zero_lt_one (div_pos hg hp)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htg : t ≤ γ/p := min_le_right _ _
  have h0 : f 0 ≤ 0 := by simp [f,hr.le]
  have h1 : 0 < f t := by
    have ht2 : p*t < 1 := by nlinarith
    have he : ρ*(1-p*t/γ)*(1-t)=0 := by
      unfold t
      rcases min_choice (1:ℝ) (γ/p) with e|e
      · rw [e];ring
      · rw [e,mul_div_cancel₀ _ hp.ne',div_self hg.ne'];ring
    unfold f
    rw [he,sub_zero];exact mul_pos ht (sub_pos.mpr ht2)
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc ht.le (show ContinuousOn f _ by unfold f;fun_prop)
    (show 0 ∈ Set.Icc (f 0) (f t) from ⟨h0,h1.le⟩)
  have hx' : x < t := hx.2.lt_of_ne (by intro h;rw [h] at hfx;linarith)
  have hb : Benchmark γ p ρ x := ⟨hx.1,hx'.trans_le ht1,
    by rw [mul_comm];exact (lt_div_iff₀ hp).mp (hx'.trans_le htg),sub_eq_zero.mp hfx⟩
  refine ⟨x,hb,fun y hy => le_antisymm ?_ ?_⟩
  · exact benchmark_mono hg hp hq hr hy.2.1 hb hy.2.2.2.le
  exact benchmark_mono hg hp hq hr hb.2.1 hy hb.2.2.2.le

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p γ ρ : ℝ}

theorem E_lt_one (hp : Density p) (f : Bits ι → ℝ) (hf : ∀ b, f b < 1) : E p f < 1 := by
  obtain ⟨b,hb,hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ b : Bits ι, mass p b ≠ 0 by rw [mass_sum];norm_num)
  rw [←E_const ι p 1]
  exact sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hf c).le (mass_pos hp c))
    ⟨b,hb,mul_lt_mul_of_pos_left (hf b) (lt_of_le_of_ne (mass_pos hp b) (Ne.symm hb'))⟩

theorem cross_lt [Nonempty ι] (hp : Density p) (B : Matrix κ ι ℂ) : cross p B B < Fintype.card ι := by
  have he (i : ι) : E p (fun b => val B (W B (update b i true)) B i) < 1 :=
    E_lt_one hp _ (fun b => (val_range B b i).2)
  exact (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => he i)).trans_le (by simp)

end ManovaMoments
