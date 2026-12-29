module

public import Proofs.Decondition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Nonempty ι] {k : ℕ} {p ρ γ e : ℝ}

def uniformErasure (k : ℕ) (B : Matrix κ ι ℂ) :=
  ave (fun S => rt (mask 0 (bitsOf S) * (normal (B*mask 0 (bitsOf S)))⁻¹)) k / k

def uniformCapacity (k : ℕ) (F : Matrix κ ι ℂ) (ρ : ℝ) :=
  ave (fun S => logPower F (bitsOf S) ρ) k / k

omit [DecidableEq ι] [DecidableEq κ] in
theorem mean_strength (B : Matrix κ ι ℂ) (he : rt (Bᴴ * B) = ρ * Fintype.card ι) :
    (∑ i, strength B i)/Fintype.card ι = 1+ρ := by
  simp only [rt,trace,Matrix.diag_apply,Complex.re_sum] at he
  rw [div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card ι:ℝ)≠0)]
  simp [strength,sum_add_distrib,he,add_mul]

omit [DecidableEq κ] in
theorem fixed_transfer (f : Finset ι → ℝ) (B : Matrix κ ι ℂ) (hf : Controlled (strength B) f)
    (hp : 0 < p) (hq : p < 1) (hm : Fintype.card ι * p = k)
    (he : rt (Bᴴ * B) = ρ * Fintype.card ι) :
    (Fintype.card ι:ℝ) * |E p (fun b => f (support b)) / ((Fintype.card ι:ℝ)*p) -
      ave f k / k| ≤ 24 * (1+ρ)/p := by
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : k < Fintype.card ι := by
    exact_mod_cast (show (k:ℝ) < Fintype.card ι by rw [←hm];nlinarith)
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by rw [←hm];exact mul_pos hn hp)
  have hc := hf.fixed (fun i => zero_le_one.trans (strength_ge B i)) hk hk0 ⟨hp.le,hq.le⟩ hm
  rw [mean_strength B he] at hc
  rw [←hm,←sub_div,abs_div,abs_of_pos (mul_pos hn hp),←mul_div_assoc,mul_div_mul_left _ _ hn.ne']
  exact div_le_div_of_nonneg_right hc hp.le

omit [Nonempty ι] in
theorem stat_val (B : Matrix κ ι ℂ) (S : Finset ι) :
    rt (mask 0 (bitsOf S) * (normal (B*mask 0 (bitsOf S)))⁻¹) =
      (S.card:ℝ)-traceStat B S := by
  have he : rt (mask 0 (bitsOf S)) = S.card := by
    simp [rt,trace,mask,bit,bitsOf]
  rw [trace_selected,he,traceStat,rt_sub,rt,rt,trace_one,Complex.natCast_re]

theorem uniform_trace (B : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1)
    (hm : Fintype.card ι * p = k) (he : rt (Bᴴ * B) = ρ * Fintype.card ι) :
    (Fintype.card ι:ℝ)*|erasure p B - uniformErasure k B| ≤ 24*(1+ρ)/p := by
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : k < Fintype.card ι := by
    exact_mod_cast (show (k:ℝ) < Fintype.card ι by rw [←hm];nlinarith)
  have h0 (S : Finset ι) (hS : S.card=k) :
      rt (mask 0 (bitsOf S) * (normal (B*mask 0 (bitsOf S)))⁻¹) =
      (k:ℝ)-traceStat B S := by rw [stat_val,hS]
  have h1 (b : Bits ι) :
      rt (mask 0 b * (normal (B*mask 0 b))⁻¹) = pop b-traceStat B (support b) := by
    have hh := stat_val B (support b)
    rw [show bitsOf (support b)=b from (subsets ι).left_inv b] at hh
    exact hh
  have h2 : ave (fun _ : Finset ι => (k:ℝ)) k = k := by
    rw [ave,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (layer_pos hk.le).ne']
  have hh := fixed_transfer _ B (trace_controlled B) hp hq hm he
  unfold erasure
  simp_rw [h1]
  rw [E_sub,E_pop,uniformErasure,ave_congr h0,ave_sub,h2,sub_div,sub_div,hm,sub_sub_sub_cancel_left,abs_sub_comm]
  rwa [hm] at hh

theorem uniform_log (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hr : 0 < ρ)
    (hm : Fintype.card ι * p = k) (he : rt (Fᴴ * F) = Fintype.card ι) :
    (Fintype.card ι:ℝ)*|capacity p F ρ - uniformCapacity k F ρ| ≤ 24*(1+ρ)/p := by
  let B := (((Real.sqrt ρ:ℝ):ℂ) • F)
  have h (S : Finset ι) : logStat B S = logPower F (bitsOf S) ρ := by
    rw [logStat,logPower,scaled_ridge F _ _ hr.le]
  have hh := fixed_transfer _ B (log_controlled B) hp hq hm (scaled_energy F ρ hr.le he)
  simpa only [capacity,uniformCapacity,funext h,show ∀ b : Bits ι, bitsOf (support b)=b from
    (subsets ι).left_inv] using hh

end ManovaMoments
