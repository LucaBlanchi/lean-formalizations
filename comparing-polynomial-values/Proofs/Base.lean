module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases

@[expose] public noncomputable section

open Polynomial Finset
namespace PolyPowers

def Pos (P : ℤ[X]) := ∀ i, 0 ≤ P.coeff i

def expSet (P : ℤ[X]) := {e : ℕ | Pos (P ^ e)}

lemma Pos.one : Pos 1 := fun i => by rw [coeff_one]; split <;> norm_num

lemma Pos.mul {P Q : ℤ[X]} (p : Pos P) (q : Pos Q) : Pos (P*Q) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg (fun _ _ => mul_nonneg (p _) (q _))

lemma Pos.pow {P : ℤ[X]} (p : Pos P) (n : ℕ) : Pos (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Pos.one
  | succ n ih => rw [pow_succ]; exact ih.mul p

lemma unit_pow {P : ℤ[X]} (h : P.coeff 0 = 1) (a : ℕ) : (P^a).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero] at h ⊢
  simp [h]

lemma conv_range (p q : ℤ[X]) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ range (n+1), p.coeff i * q.coeff (n-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n

lemma linear_pow {P : ℤ[X]} (h : P.coeff 0 = 1) (a : ℕ) :
    (P^a).coeff 1 = a * P.coeff 1 := by
  induction a with
  | zero => simp [coeff_one]
  | succ a ih =>
    rw [pow_succ,conv_range]
    simp [Finset.sum_range_succ,unit_pow h,ih,h]; ring

lemma convolve {D : ℕ} (p q : ℤ[X]) (low : p.natDegree < D) (n : ℕ) :
    (p*q).coeff n = ∑ i : Fin D, p.coeff i.val *
      if i.val ≤ n then q.coeff (n-i.val) else 0 := by
  rw [conv_range]
  let term (i : ℕ) := p.coeff i * if i ≤ n then q.coeff (n-i) else 0
  trans ∑ i ∈ range (n+1), term i
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp [term,show i ≤ n by omega]
  rw [show (∑ i : Fin D, p.coeff i.val * if i.val ≤ n then q.coeff (n-i.val) else 0) =
      ∑ i ∈ range D, term i from Fin.sum_univ_eq_sum_range term D]
  rcases le_total (n+1) D with h|h
  · apply sum_subset (range_mono h)
    intro i _ hi
    rw [mem_range] at hi
    simp [term,show ¬i ≤ n by omega]
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  rw [mem_range] at hi
  simp [term,coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

lemma initial_layer {P : ℤ[X]} (h : P.coeff 0 = 1) {a b : ℕ} (ba : a < b)
    {k : ℕ} (e : (P^(b-a)).coeff k < 0) :
    ∃ Q : ℤ[X], (∀ i ≤ k, 0 ≤ (P^a * Q).coeff i) ∧ (P^b * Q).coeff k < 0 := by
  let Z := 1 - P^a
  let Q := ∑ i ∈ range (k+1), Z^i
  have inv : P^a * Q = 1 - Z^(k+1) := by
    have hh := mul_geom_sum Z (k+1)
    change (Z-1)*Q = _ at hh
    rw [show Z - 1 = -(P^a) by unfold Z; ring,neg_mul] at hh
    exact neg_injective (by rw [hh,neg_sub])
  have d : X^(k+1) ∣ Z^(k+1) :=
    pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [Z,unit_pow h])) _
  refine ⟨Q,fun i hi => ?_,?_⟩
  · rw [inv,coeff_sub,X_pow_dvd_iff.mp d i (by omega),sub_zero]
    exact Pos.one i
  rw [show P^b * Q = P^(b-a) * (P^a * Q) by
        rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ba.le],inv,mul_sub,mul_one,coeff_sub,
      X_pow_dvd_iff.mp (dvd_mul_of_dvd_right d (P^(b-a))) k (by omega),sub_zero]
  exact e

lemma separate {P : ℤ[X]} (h : P.coeff 0 = 1) (lin : 0 < P.coeff 1)
    {a b : ℕ} (e : a ≠ b) (bad : a < b → ¬Pos (P^(b-a))) :
    ∃ (Q : ℤ[X]) (k : ℕ), (∀ i ≤ k, 0 ≤ (P^a * Q).coeff i) ∧ (P^b * Q).coeff k < 0 := by
  rcases e.lt_or_gt with l|l
  · have u := bad l
    unfold Pos at u
    push Not at u
    obtain ⟨k,g⟩ := u
    obtain ⟨Q,v,z⟩ := initial_layer h l g
    exact ⟨Q,k,v,z⟩
  let Q := 1 - C ((a : ℤ) * P.coeff 1) * X
  have eq (j : ℕ) : (P^j * Q).coeff 1 = (j : ℤ)*P.coeff 1 - a * P.coeff 1 := by
    rw [conv_range]
    simp [sum_range_succ,Q,unit_pow h,linear_pow h,coeff_one]; ring
  refine ⟨Q,1,?_,?_⟩
  · intro i hi
    interval_cases i
    · simp [Q,unit_pow h]
    rw [eq]; linarith
  rw [eq]
  exact sub_neg.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast l) lin)

end PolyPowers
