module

public import Proofs.LegendreLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Legendre
open ZMod
variable {N m d : ℕ} [Fact N.Prime]
local notation "K" => ZMod N
local notation "ψ" => ZMod.stdAddChar


theorem N_pos (N : ℕ) [Fact N.Prime] : (0:ℝ) < N := by
  exact_mod_cast NeZero.pos N

theorem chord (a : K) (h : 2*a.val ≤ N) : 4*(a.val:ℝ)/N ≤ ‖ψ a - 1‖ := by
  have hn := N_pos N
  have hh : 2*(a.val:ℝ)/N ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast h)
  have he : ψ a = Complex.exp (Complex.I*((2*Real.pi*a.val/N:ℝ):ℂ)) := by
    have hu := stdAddChar_coe (N:=N) (a.val:ℤ)
    push_cast at hu ⊢
    rw [ZMod.natCast_zmod_val] at hu
    rw [hu]
    congr 1
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have hw := Real.le_sin_mul (by positivity) hh
  rw [show 2*Real.pi*a.val/N/2 = Real.pi/2*(2*a.val/N) by ring]
  apply le_trans _ (le_abs_self _)
  rw [show 4*(a.val:ℝ)/N = 2*(2*a.val/N) by ring]
  linarith only [hw]

def coeff (m : ℕ) (a : K) := (∑ i ∈ range m, ψ (a*(i:K)))/(N:ℂ)

theorem powers (a : K) (i : ℕ) : ψ (a*(i:K))=ψ a ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ,mul_add,mul_one,psi_add,ih,pow_succ]

theorem coeff_geometric (m : ℕ) (a : K) : ‖coeff m a‖*(N:ℝ)*‖ψ a - 1‖ ≤ 2 := by
  have hn := N_pos N
  rw [coeff,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ hn.ne',←norm_mul]
  simp_rw [powers]
  rw [geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow,psi_norm,one_pow,norm_one];norm_num)

theorem coeff_small {a : ZMod N} (m : ℕ) (ha : a≠0) (hh : 2*a.val ≤ N) :
    ‖coeff m a‖ ≤ (a.val:ℝ)⁻¹ := by
  have hn := N_pos N
  have hv : 0 < (a.val:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (show a.val ≠ 0 by simpa using ha)
  have he := (mul_le_mul_of_nonneg_left (chord a hh)
    (mul_nonneg (norm_nonneg (coeff m a)) hn.le)).trans (coeff_geometric m a)
  rw [←mul_div_assoc,mul_right_comm, mul_div_cancel_right₀ _ hn.ne'] at he
  rw [←one_div,le_div_iff₀ hv]
  nlinarith

theorem coeff_neg (m : ℕ) (a : K) : ‖coeff m (-a)‖ = ‖coeff m a‖ := by
  rw [coeff,coeff,norm_div,norm_div]
  simp_rw [neg_mul,psi_neg,←map_sum]
  rw [RCLike.norm_conj]

theorem val_total : ∑ a : K, (a.val:ℝ)⁻¹ ≤ 1 + Real.log N := by
  have he : ∑ a : K, (a.val:ℝ)⁻¹ = ∑ i ∈ range N, (i:ℝ)⁻¹ := by
    refine sum_bij' (fun a _ => a.val) (fun i _ => (i:K)) (fun a _ => mem_range.mpr a.val_lt)
      (fun i _ => mem_univ _) (fun a _ => natCast_zmod_val a)
      (fun i hi => val_cast_of_lt (mem_range.mp hi)) (fun _ _ => rfl)
  rw [he,←add_sum_erase _ _ (mem_range.mpr (NeZero.pos N)),Nat.cast_zero,_root_.inv_zero,zero_add]
  have hw : (range N).erase 0 ⊆ Icc 1 N := by
    intro i hi
    simp at hi
    exact mem_Icc.mpr (by omega)
  refine (sum_le_sum_of_subset_of_nonneg hw (fun i _ _ => by positivity)).trans ?_
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log N

theorem coeff_total (hm : m ≤ N) :
    ∑ a : K, ‖coeff m a‖ ≤ 3+2*Real.log N := by
  let g (a : K) := (a.val:ℝ)⁻¹
  have he (a : K) (ha : a≠0) : ‖coeff m a‖ ≤ g a + g (-a) := by
    by_cases h : 2*a.val ≤ N
    · exact (coeff_small m ha h).trans (le_add_of_nonneg_right (show 0 ≤ g (-a) by unfold g;positivity))
    let : NeZero a := ⟨ha⟩
    rw [←coeff_neg m a]
    exact (coeff_small m (neg_ne_zero.mpr ha)
      (by rw [val_neg_of_ne_zero];omega)).trans (le_add_of_nonneg_left (show 0 ≤ g a by unfold g;positivity))
  have hz : ‖coeff m (0:K)‖ ≤ 1 := by
    simp [coeff]
    exact (div_le_one (N_pos N)).mpr (by exact_mod_cast hm)
  rw [←add_sum_erase _ _ (mem_univ (0:K))]
  have hh : ∑ a ∈ univ.erase (0:K), ‖coeff m a‖ ≤ ∑ a, (g a + g (-a)) :=
    (sum_le_sum (fun a ha => he a (mem_erase.mp ha).1)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by unfold g;positivity))
  have hu : ∑ a, g (-a) = ∑ a, g a := Equiv.sum_comp (Equiv.neg K) g
  rw [sum_add_distrib,hu] at hh
  linarith only [hz,hh,show ∑ a, g a ≤ _ from val_total]

theorem complete (g : K → ℂ) (m : ℕ) :
    (∑ i ∈ range m, g (i:K)) = ∑ a, coeff m a * FT g (-a) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos N).ne'
  simp only [coeff,FT,Finset.sum_div,sum_mul,div_mul_eq_mul_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum,Finset.sum_div]
  rw [sum_comm]
  have hs (x : K) :
      ∑ a, ψ (a*(i:K)) * (g x*ψ (x*(-a))) / N =
        if x=(i:K) then g x else 0 := by
    have hu (a : K) : ψ (a*(i:K)) * (g x*ψ (x*(-a))) = g x*ψ (((i:K)-x)*a) := by
      rw [mul_left_comm,←psi_add,sub_mul,mul_neg,mul_comm a,sub_eq_add_neg]
    simp_rw [hu]
    rw [←Finset.sum_div,←mul_sum,orth]
    simp only [sub_eq_zero]
    by_cases h : x=(i:K)
    · rw [ite_eq_left h.symm,ite_eq_left h,mul_div_cancel_right₀ _ hn]
    rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero,zero_div]
  simp_rw [hs]
  simp

theorem weighted_sq (w x : K → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i*x i)^2 ≤ (∑ i, w i)*∑ i, w i*x i^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i)*x i)
  simpa only [←mul_assoc,Real.mul_self_sqrt (hw _),Real.sq_sqrt (hw _),mul_pow] using hh

theorem weighted_fourth (w x : K → ℂ) :
    ‖∑ i, w i*x i‖^4 ≤ (∑ i, ‖w i‖)^3 * ∑ i, ‖w i‖*‖x i‖^4 := by
  have hw (i) := norm_nonneg (w i)
  have he := norm_sum_le univ (fun i => w i*x i)
  simp only [norm_mul] at he
  have hh := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (weighted_sq _ (fun i => ‖x i‖) hw)
  have hu := weighted_sq _ (fun i => ‖x i‖^2) hw
  simp only [←pow_mul,show 2*2=4 by rfl] at hu
  have ht := pow_le_pow_left₀ (sq_nonneg _) hh 2
  rw [←pow_mul,mul_pow] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring))

def raw (m : ℕ) (i j : K) := ∑ x ∈ range m, χ ((x:K)-i)*χ ((x:K)-j)

theorem row_fourth (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (hm : m ≤ N) (i : K) :
    ∑ j ∈ univ.erase i, ‖raw m i j‖^4 ≤ (3+2*Real.log N)^4 * (6*(N:ℝ)^3) := by
  let W := ∑ a : K, ‖coeff m a‖
  have hw : 0 ≤ W := sum_nonneg fun _ _ => norm_nonneg _
  let M := (6*(N:ℝ)^3)
  have he (j) : ‖raw m i j‖^4 ≤ W^3 * ∑ a, ‖coeff m a‖ * ‖corr i j (-a)‖^4 := by
    have hu := complete (fun x => χ (x-i)*χ (x-j)) m
    unfold raw
    rw [hu]
    exact weighted_fourth _ _
  refine (sum_le_sum (s:=univ.erase i) (fun j _ => he j)).trans ?_
  rw [←mul_sum,sum_comm]
  have hh (a) : ∑ j ∈ univ.erase i, ‖coeff m a‖ * ‖corr i j (-a)‖^4 ≤ ‖coeff m a‖*M := by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (corr_fourth h2 hc i (-a)) (norm_nonneg _)
  have hu := sum_le_sum (s:=univ) (fun a _ => hh a)
  rw [←sum_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hw 3)).trans ?_
  change W^3 * (W*M) ≤ (3+2*Real.log N)^4 * M
  rw [←mul_assoc,←pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw (coeff_total hm) 4)
    (by unfold M;positivity)

theorem raw_fourth (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (hm : m ≤ N) :
    ∑ i : K, ∑ j ∈ univ.erase i, ‖raw m i j‖^4 ≤ 6*(3+2*Real.log N)^4 * (N:ℝ)^4 := by
  refine (sum_le_sum (s:=univ) (fun i _ => row_fourth h2 hc hm i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  ring

end Legendre

end ManovaMoments
