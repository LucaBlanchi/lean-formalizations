module

public import Proofs.LegendreFrame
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

theorem scale (N : ℕ) [Fact N.Prime] : (u N:ℂ)^2 = (N:ℂ)⁻¹ := by rw [←Complex.ofReal_pow,u_sq,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem entry_diff (i j : K) :
    ‖(u N:ℂ)*(χ i + u N)*((u N:ℂ)*(χ j + u N))-(N:ℂ)⁻¹ * (χ i*χ j)‖ ≤
      (N:ℝ)⁻¹*(3*u N) := by
  let c := (u N:ℂ)
  have he : c*(χ i+c)*(c*(χ j+c))-(N:ℂ)⁻¹*(χ i*χ j) =
      (N:ℂ)⁻¹*(χ i + χ j + c)*c := by
    rw [←scale N];unfold c;ring
  rw [he,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,mul_assoc]
  have hu : ‖c‖ = u N := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (u_pos (NeZero.pos _))]
  rw [hu]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (u_pos (NeZero.pos _)).le) (by positivity)
  have hx := (norm_add_le (χ i + χ j) c).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (chi_norm i) (chi_norm j))) (hu.trans_le (u_small N)))
  linarith

theorem gram_diff (hm : m ≤ N) (i j : K) :
    ‖((Z N m)ᴴ * Z N m) i j - (N:ℂ)⁻¹ * raw m i j‖ ≤ 3*u N := by
  rw [Matrix.mul_apply,raw_fin,mul_sum,←sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have h (x : Fin m) :=
    entry_diff (embed N x - i) (embed N x - j)
  simp only [Z,of_apply,conjTranspose_apply,Complex.star_def,map_mul,map_add,Complex.conj_ofReal,chi_real]
  refine (sum_le_sum (s:=univ) (fun x _ => h x)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←div_eq_mul_inv]
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (u_pos (NeZero.pos N)).le)
    ((div_le_one (N_pos N)).mpr (by exact_mod_cast hm))

theorem gram_diag (hm : m ≤ N) (i : K) :
    ‖((Z N m)ᴴ * Z N m) i i - ((m:ℝ)/N:ℝ)‖ ≤ 4*u N := by
  let P := (Z N m)ᴴ * Z N m
  have he : P i i - ((m:ℝ)/N:ℝ) =
      P i i - (N:ℂ)⁻¹ * raw m i i + (N:ℂ)⁻¹*(raw m i i - m) := by
    push_cast;ring
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add (gram_diff hm i i) ?_).trans_eq
    (show 3*u N + u N = 4*u N by ring))
  rw [norm_mul,norm_inv,Complex.norm_natCast,←u_sq]
  exact (mul_le_of_le_one_right (sq_nonneg _) (raw_diag hm i)).trans
    (by rw [sq];exact mul_le_of_le_one_right (u_pos (NeZero.pos N)).le (u_small N))

theorem fourth_sum (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have hh : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2,sq_nonneg (a^2-b^2)]

theorem gram_fourth (hm : m ≤ N) (i j : K) :
    ‖((Z N m)ᴴ * Z N m) i j‖^4 ≤
      8*((3*u N)^4 + ((N:ℝ)⁻¹)^4*‖raw m i j‖^4) := by
  have he := (norm_le_norm_sub_add _ ((N:ℂ)⁻¹ * raw m i j)).trans
    (add_le_add_left (gram_diff hm i j) _)
  rw [norm_mul,norm_inv,Complex.norm_natCast] at he
  rw [←mul_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) he 4).trans (fourth_sum _ _)

theorem off_bound (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (hm : m ≤ N) :
    offFourth ((Z N m)ᴴ * Z N m) ≤ 648 + 48*(3+2*Real.log N)^4 := by
  let G := (Z N m)ᴴ * Z N m
  have he (i : K) :
      (∑ j, if i=j then 0 else ‖G i j‖^4) ≤
      8*(N*(3*u N)^4 + ((N:ℝ)⁻¹)^4*∑ j ∈ univ.erase i, ‖raw m i j‖^4) := by
    rw [←add_sum_erase _ _ (mem_univ i),ite_eq_left rfl,zero_add]
    rw [sum_congr rfl (fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1))]
    refine (sum_le_sum (s:=univ.erase i) (fun j _ => gram_fourth hm i j)).trans ?_
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    have hn : ((univ.erase i).card:ℝ) ≤ N := by
      exact_mod_cast (card_le_univ (univ.erase i)).trans_eq (ZMod.card _)
    gcongr
  refine (sum_le_sum (s:=univ) (fun i _ => he i)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,card_univ,ZMod.card]
  have hn := N_pos N
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (raw_fourth h2 hc hm) (by positivity : 0 ≤ ((N:ℝ)⁻¹)^4)) _)
    (by norm_num : (0:ℝ)≤8)) ?_
  rw [mul_pow,show u N^4 = ((N:ℝ)⁻¹)^2 by rw [←u_sq,←pow_mul]]
  field_simp
  nlinarith

theorem diag_shift (hm : m ≤ N) (γ : ℝ) :
    diagCost ((Z N m)ᴴ * Z N m) γ ≤ 32 + 2*N*((m:ℝ)/N-γ)^2 := by
  let P := (Z N m)ᴴ * Z N m
  have hh (i : K) : ‖P i i - γ‖^2 ≤ 2*((4*u N)^2 + ((m:ℝ)/N-γ)^2) := by
    have hu := (norm_sub_le_norm_sub_add_norm_sub (P i i) (((m:ℝ)/N:ℝ):ℂ) (γ:ℂ)).trans
      (add_le_add_left (gram_diag hm i) _)
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hu
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
    nlinarith [sq_nonneg (4*u N - |(m:ℝ)/N-γ|),sq_abs ((m:ℝ)/N-γ)]
  refine (sum_le_sum (s:=univ) (fun i _ => hh i)).trans_eq ?_
  have hn := N_pos N
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_pow,u_sq]
  field_simp;ring

theorem fit (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (hm : m ≤ N) (d : ℕ) :
    let A := padded N m d
    diagCost (Aᴴ*A) ((m:ℝ)/(N+d)) + offFourth (Aᴴ*A) ≤
      680 + 2*d + 48*(3+2*Real.log N)^4 := by
  let A := padded N m d
  let γ := (m:ℝ)/(N+d)
  let P := (Z N m)ᴴ * Z N m
  have he (i j : K) : (Aᴴ*A) (.inl i) (.inl j) = P i j := rfl
  have hr (i : K ⊕ Fin d) (j : Fin d) : (Aᴴ*A) i (.inr j) = 0 := by
    simp [A,padded,Matrix.mul_apply,Binary.join]
  have hl (i : Fin d) (j : K ⊕ Fin d) : (Aᴴ*A) (.inr i) j = 0 := by
    simp [A,padded,Matrix.mul_apply,Binary.join]
  have h1 : diagCost (Aᴴ*A) γ = diagCost P γ + d*γ^2 := by
    rw [diagCost,Fintype.sum_sum_type]
    simp only [he,hr,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin];rfl
  have h3 : offFourth (Aᴴ*A) = offFourth P := by
    simp [offFourth,Fintype.sum_sum_type,he,hr,hl]
  have ht := Binary.pad_cost (Nat.cast_nonneg (α:=ℝ) m) (N_pos N) (by exact_mod_cast hm)
    (show (N:ℝ)≤N+d by simp)
  have h4 : diagCost P γ ≤ 32 + 2*N*((m:ℝ)/N-γ)^2 := diag_shift hm _
  have h5 : offFourth P ≤ 648+48*(3+2*Real.log N)^4 := off_bound h2 hc hm
  change diagCost (Aᴴ*A) γ + offFourth (Aᴴ*A) ≤ _
  rw [h1,h3]
  unfold γ at *
  nlinarith only [h4,h5,ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg ((m:ℝ)/(N+d)))]

theorem different_scales (d : ℕ) :
    (N:ℝ)*(N:ℝ)*(u N - u (N+d))^2 ≤ d := by
  have hn := N_pos N
  have h1 := u_pos (n:=N+d) (by have := NeZero.pos N;omega)
  have h2 : u (N+d) ≤ u N := by
    unfold u
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt (by simp))
  have he : (u N-u (N+d))^2 ≤ u N^2-u (N+d)^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)*N)).trans ?_
  rw [u_sq,u_sq,Nat.cast_add]
  field_simp
  nlinarith

theorem norm_three (x y z : ℂ) :
    ‖x+y+z‖^2 ≤ 4*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have he := (norm_add_le (x+y) z).trans (sub_le_iff_le_add.mp
    (by linarith [norm_add_le x y] : ‖x+y‖+‖z‖-‖z‖ ≤ ‖x‖+‖y‖))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖y‖-‖z‖)]

theorem central (i j : K) (d : ℕ) :
    ‖(u (N+d):ℂ)*symbol (i-j) - (u N:ℂ)*(χ (i-j)+u N)‖^2 ≤
      4*((u N - u (N+d))^2 + (if i=j then (N:ℝ)⁻¹ else 0) + ((N:ℝ)⁻¹)^2) := by
  let c := (u N:ℂ)
  let v := (u (N+d):ℂ)
  let a := symbol (i-j)
  have ha : ‖a‖=1 := by rcases symbol_sign (i-j) with h|h <;> simp [a,h]
  have he : v*a-c*(χ (i-j)+c) = (v-c)*a + c*(a-χ (i-j)) + -(c^2) := by ring
  have h1 : ‖(v-c)*a‖^2 = (u N-u (N+d))^2 := by
    unfold v c
    rw [norm_mul,ha,mul_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      sub_sq_comm]
  have h2 : ‖c*(a-χ (i-j))‖^2 = if i=j then (N:ℝ)⁻¹ else 0 := by
    by_cases h : i=j
    · simp [c,a,h,symbol,chi_zero,Complex.norm_real,Real.norm_eq_abs,u_sq]
    simp [a,symbol,sub_ne_zero.mpr h,h]
  have h3 : ‖-(c^2)‖^2 = ((N:ℝ)⁻¹)^2 := by
    unfold c
    rw [norm_neg,scale,norm_inv,Complex.norm_natCast]
  rw [he,←h1,←h2,←h3]
  exact norm_three _ _ _

theorem central_row (i : K) (d : ℕ) :
    ∑ j : K, ‖(u (N+d):ℂ)*symbol (i-j) - (u N:ℂ)*(χ (i-j)+u N)‖^2 ≤
      4*(N*(u N-u (N+d))^2+2*(N:ℝ)⁻¹) := by
  refine (sum_le_sum (s:=univ) (fun j _ => central i j d)).trans_eq ?_
  have hn := N_pos N
  rw [←mul_sum,sum_add_distrib,sum_add_distrib]
  simp [ZMod.card]
  field_simp;ring

theorem central_total (hm : m ≤ N) (d : ℕ) :
    (m:ℝ)* (4*(N*(u N-u (N+d))^2+2*(N:ℝ)⁻¹)) ≤ 4*(d+2) := by
  have hn := N_pos N
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m:ℝ)≤N) (by positivity)).trans ?_
  linarith only [different_scales (N:=N) d,mul_inv_cancel₀ hn.ne']

omit [Fact N.Prime] in
theorem scale_symbol (hm : 0 < m) (d : ℕ) :
    (Real.sqrt ((m:ℝ)/(N+d)):ℂ) * (Real.sqrt m:ℂ)⁻¹ = u (N+d) := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hs := Real.sqrt_pos.mpr hp
  rw [←Complex.ofReal_inv,←Complex.ofReal_mul,u,Real.sqrt_div hp.le,Nat.cast_add,
    div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hs.ne',one_mul]

theorem central_distance (hm : 0 < m) (hN : m ≤ N) (d : ℕ) :
    let γ := (m:ℝ)/(N+d)
    sqm ((Real.sqrt γ:ℂ) • frame N m d - padded N m d) ≤ 5*d+8 := by
  let γ := (m:ℝ)/(N+d)
  let A := (Real.sqrt γ:ℂ) • frame N m d - padded N m d
  have he (i : Fin m) (j : K) :
      A i (.inl j) = (u (N+d):ℂ)*symbol (embed N i-j) - (u N:ℂ)*(χ (embed N i-j)+u N) := by
    change (Real.sqrt ((m:ℝ)/(N+d)):ℂ) * ((Real.sqrt m:ℂ)⁻¹ * symbol (embed N i-j)) - _ = _
    rw [←mul_assoc,scale_symbol hm];rfl
  have hh (j : Fin d) : squared (fun i => A i (.inr j)) = γ := by
    have hu : squared (fun i => frame N m d i (.inr j)) = 1 := by
      rw [←Complex.ofReal_inj,←diag_gram,unit hm,Complex.ofReal_one]
    have hv (i : Fin m) : A i (.inr j) = (Real.sqrt γ:ℂ)*frame N m d i (.inr j) := by
      simp [A,padded,Binary.join]
    simp only [squared,hv,norm_mul,mul_pow,←mul_sum]
    change _ * squared (fun i => frame N m d i (.inr j)) = _
    rw [hu,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by unfold γ;positivity)]
  have hg : γ ≤ 1 := (div_le_one (by have := N_pos N; positivity)).mpr
    ((show (m:ℝ)≤N by exact_mod_cast hN).trans (by simp))
  change sqm A ≤ _
  rw [sqm_cols,Fintype.sum_sum_type]
  simp_rw [hh]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold squared
  rw [sum_comm]
  simp_rw [he]
  have hw := sum_le_sum (s:=univ) (fun i : Fin m => fun _ => central_row (embed N i) d)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hw
  linarith only [hw.trans (central_total hN d),mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) d) hg]

theorem distance (hm : 0 < m) (hN : m ≤ N) (d : ℕ) :
    let γ := (m:ℝ)/(N+d)
    sqm ((Real.sqrt 1:ℂ) • frame N m d - (Real.sqrt (1/γ):ℂ) • padded N m d) ≤
      1/γ * (5*d+8) := by
  let γ := (m:ℝ)/(N+d)
  have hg : 0 < γ := by unfold γ;have := N_pos N;positivity
  have he : (Real.sqrt (1/γ):ℂ)*(Real.sqrt γ:ℂ) = Real.sqrt 1 := by
    rw [←Complex.ofReal_mul,←Real.sqrt_mul (by positivity),div_mul_cancel₀ _ hg.ne']
  let A := (Real.sqrt γ:ℂ) • frame N m d - padded N m d
  have ha :
      (Real.sqrt 1:ℂ) • frame N m d - (Real.sqrt (1/γ):ℂ) • padded N m d =
      (Real.sqrt (1/γ):ℂ) • A := by unfold A;rw [smul_sub,smul_smul,he]
  change sqm (_ - (Real.sqrt (1/γ):ℂ) • padded N m d) ≤ _
  rw [ha,sqm,scaled_gram _ (by positivity),rt_smul]
  exact mul_le_mul_of_nonneg_left (central_distance hm hN d) (by positivity)

end Legendre

end ManovaMoments
