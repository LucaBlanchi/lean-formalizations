module

public import Proofs.Cost.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A negative coefficient forces a long block of ones in binary.
A sparse positive suffix evaluated at any suitably sized power of two
cannot have this property. No alignment of the two bit grids is needed. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Polynomial

variable {p : ℤ[X]} {T X B k n M : ℕ}

lemma negative_block (big : B+1 < T) (small : ∀ i, (p.coeff i).natAbs ≤ B)
    (neg : p.coeff k < 0) :
    ∃ b : ℕ, 0 < b ∧ b < (B+1)*T^k ∧ (T:ℤ)^(k+1) ∣ p.eval (T:ℤ)+b := by
  induction k generalizing p with
  | _ =>
    have e : p.eval (T:ℤ) = T*p.divX.eval (T:ℤ)+p.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [eval_add,eval_mul,eval_C,eval_X]
    have s := small 0
    first
    | refine ⟨(-p.coeff 0).toNat,by omega,by rw [pow_zero,mul_one];omega,?_⟩
      rw [e,Int.toNat_of_nonneg (by omega),add_neg_cancel_right,pow_one]
      exact dvd_mul_right _ _
    | rename_i k ih
      obtain ⟨b,hb,le,d⟩ := ih (p:=p.divX) (fun i => by rw [coeff_divX];exact small _)
        (by rwa [coeff_divX])
      have lo : 0 < (T:ℤ)*b-p.coeff 0 := by
        have := Nat.le_mul_of_pos_right T hb
        zify at this
        omega
      refine ⟨((T:ℤ)*b-p.coeff 0).toNat,by omega,?_,?_⟩
      · have u := Nat.mul_le_mul_left T le
        rw [Nat.mul_succ,Nat.mul_left_comm,← pow_succ'] at u
        zify at u ⊢
        omega
      rw [e,Int.toNat_of_nonneg lo.le,pow_succ' _ (k+1),
        show (T:ℤ)*p.divX.eval (T:ℤ)+p.coeff 0+(T*b-p.coeff 0) = T*(p.divX.eval (T:ℤ)+b) by ring]
      exact mul_dvd_mul_left _ d

lemma grid (hp : PowerTwo X) (ht : PowerTwo T) (x : 1 < X) (h : 2*(B+1)*X ≤ T) (k : ℕ) :
    ∃ j, X^(j+1) ∣ T^(k+1) ∧ 2*(B+1)*T^k ≤ X^(j+1) := by
  obtain ⟨e,rfl⟩ := hp
  obtain ⟨f,rfl⟩ := ht
  have ep : 0 < e := by by_contra! l;rw [Nat.eq_zero_of_le_zero l,pow_zero] at x;omega
  have ef : e ≤ f := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*(B+1))).trans h)
  let m := f*(k+1)/e
  have mp : 0 < m := Nat.div_pos (ef.trans (Nat.le_mul_of_pos_right _ (by omega))) ep
  have em : e*m ≤ f*(k+1) := Nat.mul_div_le _ _
  have top : f*(k+1) ≤ e*m+e := by
    have := Nat.mod_add_div (f*(k+1)) e
    have := Nat.mod_lt (f*(k+1)) ep
    unfold m;omega
  refine ⟨m-1,?_⟩
  rw [Nat.sub_add_cancel mp]
  constructor
  · rw [←pow_mul,←pow_mul]
    exact pow_dvd_pow _ em
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^e)
  calc
    _ = 2*(B+1)*2^e*(2^f)^k := by ring
    _ ≤ 2^f*(2^f)^k := Nat.mul_le_mul_right _ h
    _ ≤ _ := by
      rw [←pow_succ',←pow_mul,←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) top

lemma thin_positive (th : Thin X n M) (hx : PowerTwo X) (ht : PowerTwo T)
    (x : 2*M < X) (xm : 1 < X) (h : 2*(weight p+1)*X ≤ T)
    (e : p.eval (T:ℤ) = n) : PositiveCoeffs p := by
  intro k
  by_contra! neg
  have big : weight p+1 < T := by
    have := Nat.le_mul_of_pos_right (2*(weight p+1)) (by omega : 0 < X)
    omega
  obtain ⟨b,hb,le,d⟩ := negative_block big (coeff_weight p) neg
  obtain ⟨j,dv,l⟩ := grid hx ht xm h k
  have dm : X^(j+1) ∣ n+b := dvd_trans dv (by rw [e] at d;exact_mod_cast d)
  have lm := th.mod_le (by omega) j
  have l' : 2*(n % X^(j+1)) < X^(j+1) := by
    conv_rhs => rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 lm).trans_lt (by
      rw [←mul_assoc];exact Nat.mul_lt_mul_of_pos_right x (by positivity))
  rw [mul_assoc] at l
  have d' : X^(j+1) ∣ n % X^(j+1) + b := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd dm]
  have := Nat.le_of_dvd (by omega) d'
  omega

end AMC.Cost
