module

public import Proofs.Expect
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}

def slope (f : Bits ι → ℂ) (b : Bits ι) := ∑ i, ‖jump i f b‖^2

theorem slope_pos (f : Bits ι → ℂ) (b : Bits ι) : 0 ≤ slope f b :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem var (hp : Density p) (f : Bits ι → ℂ) :
    E p (fun b => ‖f b‖^2) ≤ ‖mean p f‖^2 + p*(1-p)*E p (slope f) := by
  unfold slope; rw [E_sum];exact efron_stein hp f

theorem rough (hp : Density p) (f : Bits ι → ℂ) :
    E p (fun b => ‖f b‖^2) ≤ ‖mean p f‖^2 + E p (slope f) := by
  refine (var hp f).trans (add_le_add_right
    (mul_le_of_le_one_left (E_pos hp (slope_pos f)) ?_) _)
  nlinarith [sq_nonneg (p-1/2)]

theorem count_jump (x y : ℂ) :
    ‖((‖x‖^2:ℝ):ℂ)-((‖y‖^2:ℝ):ℂ)‖^2 ≤
      8 * ‖x‖^2 * ‖x-y‖^2 + 2 * ‖x-y‖^4 := by
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sq_sub_sq, mul_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
  rw [sq_abs] at h
  have he : ‖x‖ + ‖y‖ ≤ 2 * ‖x‖ + ‖x-y‖ := by linarith [neg_le_abs (‖x‖-‖y‖),abs_norm_sub_norm_le x y]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) he 2) h (sq_nonneg _) (sq_nonneg _)).trans ?_
  nlinarith [sq_nonneg ((2 * ‖x‖-‖x-y‖)*‖x-y‖)]

theorem slope_sq (f : Bits ι → ℂ) (b : Bits ι) :
    slope (fun a => (‖f a‖^2:ℝ)) b ≤ 1/2*‖f b‖^4+34*(slope f b)^2 := by
  have hj (i : ι) : ‖jump i (fun a => (‖f a‖^2:ℝ)) b‖^2 ≤
      (8*‖f b‖^2+2*slope f b)*‖jump i f b‖^2 := by
    have e : ‖jump i (fun a => (‖f a‖^2:ℝ)) b‖^2 ≤
        8 * ‖f b‖^2 * ‖jump i f b‖^2 + 2 * ‖jump i f b‖^4 := by
      have hb := update_eq_self i b
      cases h : b i <;> rw [h] at hb <;> simp only [jump,hb]
      · rw [norm_sub_rev,norm_sub_rev (f (update b i true))]
        exact count_jump _ _
      · exact count_jump _ _
    have ht : ‖jump i f b‖^2 ≤ slope f b :=
      single_le_sum (f:=fun i => ‖jump i f b‖^2) (fun j _ => sq_nonneg _) (mem_univ i)
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖jump i f b‖)]
  refine (sum_le_sum (fun i (_ : i ∈ univ) => hj i)).trans ?_
  rw [← mul_sum]
  change (8*‖f b‖^2+2*slope f b)*(slope f b) ≤ _
  nlinarith [sq_nonneg (‖f b‖^2 - 8*slope f b)]

theorem fourth (hp : Density p) (f : Bits ι → ℂ) :
    E p (fun b => ‖f b‖^4) ≤ 4*‖mean p f‖^4 + 72*E p (fun b => slope f b ^ 2) := by
  have h := rough hp (fun b => ((‖f b‖^2:ℝ):ℂ))
  have he : mean p (fun b => ((‖f b‖^2:ℝ):ℂ)) = ↑(E p (fun b => ‖f b‖^2)) := by
    simp [mean,E]
  rw [he] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,←pow_mul] at h
  have he := E_mono hp (slope_sq f)
  rw [E_add,E_mul,E_mul] at he
  have hsq := pow_le_pow_left₀ (E_pos hp (fun b => sq_nonneg ‖f b‖)) (rough hp f) 2
  have hs := E_sq hp (slope f)
  norm_num at h he
  linarith [sq_nonneg (‖mean p f‖^2-E p (slope f))]

end ManovaMoments
