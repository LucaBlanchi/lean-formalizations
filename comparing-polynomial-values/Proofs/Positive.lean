module

public import Proofs.Align
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary coefficient estimates for the ordinary polynomial criterion. -/
@[expose] public section
namespace AMC
open Filter Set Topology Polynomial

variable {p q : ℤ[X]} {T M : ℕ}

def PositiveCoeffs (p : ℤ[X]) : Prop := ∀ n : ℕ, 0 ≤ p.coeff n

theorem PositiveCoeffs.add (hp : PositiveCoeffs p) (hq : PositiveCoeffs q) :
    PositiveCoeffs (p+q) := fun i => by rw [coeff_add]; exact add_nonneg (hp i) (hq i)

theorem PositiveCoeffs.mul (hp : PositiveCoeffs p) (hq : PositiveCoeffs q) :
    PositiveCoeffs (p*q) := fun i => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem PositiveCoeffs.const (m : ℕ) : PositiveCoeffs (C (m : ℤ)) := by
  intro i
  rw [coeff_C]
  split <;> simp

theorem PositiveCoeffs.power (m : ℕ) : PositiveCoeffs (X^m) := by
  intro i
  rw [coeff_X_pow]
  split <;> simp

theorem PositiveCoeffs.bound (hp : PositiveCoeffs p) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow,mul_one]
  by_cases hi : i ≤ p.natDegree
  · exact Finset.single_le_sum (f:=p.coeff) (fun j _ => hp j)
      (Finset.mem_range.mpr (by omega))
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact Finset.sum_nonneg fun j _ => hp j

/-- At one point, separated integer digits are unambiguous. -/
theorem match_polys (h : p.eval (T:ℤ) = q.eval (T:ℤ))
    (hb : ∀ i, (p.coeff i - q.coeff i).natAbs < T) : p = q := by
  have ht : (T:ℤ) ≠ 0 := by have := hb 0; omega
  ext n
  induction n generalizing p q with
  | _ =>
    have e (r : ℤ[X]) : r.eval (T:ℤ) = T * r.divX.eval (T:ℤ) + r.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add r]
      rw [eval_add,eval_mul,eval_C,eval_X]
    rw [e p,e q] at h
    have d : (T:ℤ) ∣ p.coeff 0 - q.coeff 0 := ⟨q.divX.eval (T:ℤ) - p.divX.eval (T:ℤ),by linarith⟩
    have e₀ := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by simpa using hb 0))
    first
    | exact e₀
    | rename_i n ih
      rw [← coeff_divX,← coeff_divX]
      exact ih (mul_left_cancel₀ ht (by omega)) (fun i => by rw [coeff_divX,coeff_divX]; exact hb _)

def weight (p : ℤ[X]) : ℕ :=
  ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i).natAbs

theorem coeff_weight (p : ℤ[X]) (i : ℕ) : (p.coeff i).natAbs ≤ weight p := by
  by_cases hi : i ≤ p.natDegree
  · exact Finset.single_le_sum (f:=fun i => (p.coeff i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

theorem expand_match {u : ℕ} (hu : 0 < u) (hp : weight p + M < T)
    (hq : PositiveCoeffs q) (hb : q.eval 1 ≤ M)
    (he : p.eval ((T:ℤ)^u) = q.eval (T:ℤ)) :
    expand ℤ u p = q ∧ PositiveCoeffs p := by
  have h : expand ℤ u p = q := by
    refine match_polys (by rw [expand_eval]; exact he) ?_
    intro i
    have h1 := hq i
    have h2 := (hq.bound i).trans hb
    have h3 := coeff_weight p (i/u)
    rw [coeff_expand hu]
    split <;> omega
  refine ⟨h,fun i => ?_⟩
  rw [← coeff_expand_mul hu p i,h]
  exact hq _

theorem monic_bound (hp : p.Monic) (hT : 1 ≤ T) :
    |p.eval (T:ℤ) - (T:ℤ)^p.natDegree| ≤ weight p * (T:ℤ)^(p.natDegree-1) := by
  rw [eval_eq_sum_range,Finset.sum_range_succ,hp.coeff_natDegree,one_mul,add_sub_cancel_right]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  unfold weight
  rw [Nat.cast_sum,Finset.sum_range_succ,add_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (T:ℤ)),Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega)
    (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)

end AMC
