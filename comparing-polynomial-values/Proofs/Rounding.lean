module

public import Proofs.Ordinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounding the leading digits of the suffix forces the cut value itself. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology Polynomial

variable {L B m u V x y k : ℕ}

lemma ratio_step (p : ℕ[X]) (le : y ≤ x) (hN : p.natDegree ≤ 2^k)
    (hy : 0 < y) (hl : 0 < L)
    (he : (lg x-lg y)*2^k ≤ lg (4*L+1)-lg (4*L)) :
    4*L*p.eval x ≤ (4*L+1)*p.eval y := by
  have hx := hy.trans_le le
  have h : 4*L*x^(2^k) ≤ (4*L+1)*y^(2^k) := by
    by_contra! h
    have hh : lg ((4*L+1)*y^(2^k)) < lg (4*L*x^(2^k)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast h)
    rw [lg_prod (by positivity) (by positivity),lg_prod (by positivity) (by positivity),
      lg_pow,lg_pow] at hh
    push_cast at hh
    linarith
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < y^(2^k))).mp
  linarith [Nat.mul_le_mul_right (p.eval y) h,Nat.mul_le_mul_left (4*L) (poly_upper p le hN)]

lemma no_round (p : ℕ[X]) (le : y ≤ x) (hl : 0 < L) (hv : 0 < V)
    (rounds : ∃ j : ℕ, j * V ≤ p.eval y ∧ 2*p.eval y ≤ 2*(j*V)+V)
    (small : 2*p.eval 1 ≤ V) (ratio : 4*L*p.eval x ≤ (4*L+1)*p.eval y)
    (lo : 4*L*V ≤ 4*p.eval x+V) (up : 4*p.eval x*y ≤ 4*L*V*y+V) : x = y := by
  obtain ⟨j,l,h⟩ := rounds
  have hj : L ≤ j := by
    by_contra! lt
    have ub : 2*p.eval y+V ≤ 2*L*V := by
      linarith [Nat.mul_le_mul_right V (show j+1 ≤ L from lt)]
    linarith [Nat.mul_le_mul_left (4*L+1) ub,Nat.mul_le_mul_left L lo]
  by_contra ne
  have ll : L*V ≤ p.eval y := (Nat.mul_le_mul_right V hj).trans l
  have hV : V ≤ L*V := Nat.le_mul_of_pos_left V hl
  linarith [poly_lower p (lt_of_le_of_ne le (Ne.symm ne)),Nat.mul_le_mul_right (y+1) ll]

lemma weight_bound (p : ℤ[X]) {T : ℕ} (hT : 1 ≤ T) :
    |p.eval (T:ℤ) - p.leadingCoeff*(T:ℤ)^p.natDegree| ≤ weight p * (T:ℤ)^(p.natDegree-1) := by
  rw [eval_eq_sum_range,Finset.sum_range_succ,leadingCoeff,add_sub_cancel_right]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  unfold weight
  rw [Nat.cast_sum,Finset.sum_range_succ,add_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (T:ℤ)),Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega)
    (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)

lemma ordinary_close {p : ℤ[X]} (hd : 0 < p.natDegree) (hl : 0 < p.leadingCoeff)
    {t : ℕ} (ht : 4*weight p ≤ tower (t-2)) (ht' : 2 ≤ t) :
    let V := tower t^p.natDegree
    let L := p.leadingCoeff.toNat
    0 < p.eval (tower t : ℤ) ∧ 4*L*V ≤ 4*input p t+V ∧
      (∀ y : ℕ, y ≤ tower (t-2) → 4*input p t*y ≤ 4*L*V*y+V) ∧
      |lg (input p t) - lg V| ≤ lg (4*L+4) := by
  let T := tower t
  let Y := tower (t-2)
  let V := T^p.natDegree
  let L := p.leadingCoeff.toNat
  have tp : 2 ≤ T := tower_big t
  have yp : 2 ≤ Y := tower_big _
  have lv : 0 < L := by unfold L;omega
  have pv : 0 < V := by unfold V;positivity
  have sz : Y^2 ≤ T := by
    rw [show Y^2 = tower (t-2+1) from (tower_add (t-2) 1).symm]
    exact tower_mono (by omega)
  have he := abs_le.mp (weight_bound p (show 1 ≤ T by omega))
  have small (y : ℕ) (hy : y ≤ Y) : 4*weight p*T^(p.natDegree-1)*y ≤ V := by
    have h : 4*weight p*y ≤ T := (Nat.mul_le_mul ht hy).trans (by rwa [←sq])
    calc
      _ = 4*weight p*y*T^(p.natDegree-1) := by ring
      _ ≤ T*T^(p.natDegree-1) := Nat.mul_le_mul_right _ h
      _ = V := by rw [←pow_succ',Nat.sub_add_cancel hd]
  have aux (y : ℕ) (hy : y ≤ Y) :
      4*p.leadingCoeff*(T:ℤ)^p.natDegree*y ≤ 4*p.eval (T:ℤ)*y+V ∧
      4*p.eval (T:ℤ)*y ≤ 4*p.leadingCoeff*(T:ℤ)^p.natDegree*y+V := by
    have hh : 4*(weight p:ℤ)*(T:ℤ)^(p.natDegree-1)*y ≤ V := by exact_mod_cast small y hy
    constructor <;> linarith [mul_le_mul_of_nonneg_right he.1 (by positivity : 0 ≤ (y:ℤ)),
      mul_le_mul_of_nonneg_right he.2 (by positivity : 0 ≤ (y:ℤ))]
  have e := aux 1 (by omega)
  simp only [Nat.cast_one,mul_one] at e
  have lv' : 1 ≤ p.leadingCoeff := hl
  have ev : (T:ℤ)^p.natDegree = (V:ℤ) := by simp [V]
  rw [ev] at e
  have lp : 0 < p.eval (T:ℤ) := by
    linarith [mul_le_mul_of_nonneg_right lv' (by positivity : 0 ≤ (V:ℤ))]
  have ei : (input p t : ℤ) = p.eval (T:ℤ) := Int.toNat_of_nonneg lp.le
  have el : (L:ℤ) = p.leadingCoeff := Int.toNat_of_nonneg hl.le
  have lo : 4*L*V ≤ 4*input p t+V := by zify;rw [ei,el];exact e.1
  have up : 4*input p t ≤ 4*L*V+V := by zify;rw [ei,el];exact e.2
  refine ⟨lp,lo,fun y hy => ?_,abs_le.mpr ⟨?_,?_⟩⟩
  · have u := (aux y hy).2
    rw [ev] at u
    change 4*input p t*y ≤ 4*L*V*y+V
    zify
    rw [ei,el];exact u
  · have lo' : V ≤ (4*L+4) * input p t := by
      linarith [Nat.mul_le_mul_right V (show 1 ≤ L from lv),Nat.zero_le (L*input p t)]
    have pi : 0 < input p t := by omega
    have hh := lg_mono pv lo'
    rw [lg_prod (by positivity) pi] at hh
    change -lg (4*L+4) ≤ lg (input p t) - lg V
    linarith
  · have up' : input p t ≤ (4*L+4)*V := by linarith [Nat.zero_le (L*V)]
    have pi : 0 < input p t := by omega
    have hh := lg_mono pi up'
    rw [lg_prod (by positivity) pv] at hh
    change lg (input p t) - lg V ≤ lg (4*L+4)
    linarith

end AMC
