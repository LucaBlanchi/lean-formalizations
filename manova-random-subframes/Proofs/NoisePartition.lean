module

public import Proofs.NoiseSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

open Polynomial

def mass (F : Matrix κ ι ℂ) (ρ : ℝ) (S : Finset ι) :=
  (1 + (ρ:ℂ) • signal F (bitsOf S)).det.re

theorem mass_pos (F : Matrix κ ι ℂ) (hr : 0 ≤ ρ) (S : Finset ι) : 0 < mass F ρ S := by
  rw [mass,spec_det _ (signal_psd F (bitsOf S))]
  exact prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hr ((signal_psd F (bitsOf S)).eigenvalues_nonneg i))

theorem partition (F : Matrix κ ι ℂ) (ρ : ℝ) (hs : S.card=k) :
    mass F ρ S = ∑ j ∈ range (k+1), ρ^j * inside (minor F) j S := by
  let A := F * mask 0 (bitsOf S)
  let P := det (1 + (X : ℂ[X]) • (Aᴴ*A).map C)
  have he : P.eval (ρ:ℂ) = (1 + (ρ:ℂ) • signal F (bitsOf S)).det := by
    rw [signal,←Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul]
    change P.eval (ρ:ℂ) = (1+(ρ:ℂ) • (Aᴴ*A)).det
    unfold P
    rw [eval_det,matPolyEquiv_eval_eq_map]
    congr 1
    ext i j
    generalize Aᴴ * A = M
    simp [one_apply,apply_ite (Polynomial.eval (ρ:ℂ))]; exact mul_comm _ _
  have hd : P.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [show P.coeff j = _ from coeff_masked F S j]
    simp [powersetCard_eq_empty.mpr (hs ▸ hj)]
  rw [mass,←he,eval_eq_sum_range' (Nat.lt_succ_of_le hd) (ρ:ℂ),Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show P.coeff j = _ from coeff_masked F S j,←Complex.ofReal_pow,Complex.mul_re,
    Complex.re_sum,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  rfl

theorem tangent_exp (x t : ℝ) : exp t * (x+1-t) ≤ exp x := by
  rw [show x+1-t=x-t+1 by ring]
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp (x-t)) (exp_pos t).le).trans_eq ?_
  rw [←exp_add,add_sub_cancel]

omit [DecidableEq ι] in
theorem mean_exp (f : Finset ι → ℝ) (hk : k ≤ Fintype.card ι) :
    exp (ave f k) ≤ ave (fun S => exp (f S)) k := by
  have he := ave_le (ι:=ι) (k:=k) (fun S _ => tangent_exp (f S) (ave f k))
  rw [ave_mul,ave_sub,ave_add,ave_const hk,ave_const hk,add_sub_cancel_left,mul_one] at he
  exact he

theorem upper_partition [Nonempty κ] (hG : rt (Fᴴ*F) = Fintype.card ι)
    (hr : 0 ≤ ρ) (hm : k ≤ Fintype.card κ) (hn : Fintype.card κ ≤ Fintype.card ι) :
    exp (ave (fun S => log (mass F ρ S)) k) ≤
      ∑ j ∈ range (k+1), ρ^j * (k.choose j * ideal (Fintype.card κ) (Fintype.card ι) j) := by
  refine (mean_exp _ (hm.trans hn)).trans ?_
  simp only [exp_log (mass_pos F hr _)]
  rw [ave_congr (fun _ hs => partition F ρ hs),ave_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [ave_mul,inside_mean _ hj' (hm.trans hn)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (upper_volume hG (hj'.trans hm)) (Nat.cast_nonneg _)) (pow_nonneg hr _)

theorem local_exp (hf : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card=k)
    (hj : j ≤ k) (t : ℝ) (hr : 0 ≤ ρ) :
    exp t * (inside (volume F) j S + (k.choose j:ℝ) -
      k.choose j * (log (mass F ρ S) + t)) ≤ inside (minor F) j S / mass F ρ S := by
  have hh (T : Finset ι) (ht : T ∈ S.powersetCard j) :
      exp t * (volume F T + 1 - (log (mass F ρ S) + t)) ≤ minor F T / mass F ρ S := by
    have hu := hf.minor hk (show T.card ≤ k by rw [(mem_powersetCard.mp ht).2];exact hj)
    rw [volume,show log (minor F T)+1-(log (mass F ρ S)+t) =
      log (minor F T / mass F ρ S)+1-t by
        rw [log_div hu.ne' (mass_pos F hr S).ne'];ring]
    exact (tangent_exp _ _).trans_eq (exp_log (div_pos hu (mass_pos F hr S)))
  have he := sum_le_sum hh
  rw [←Finset.mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_powersetCard,hs,mul_one,←Finset.sum_div] at he
  exact he

end Noise

end ManovaMoments
