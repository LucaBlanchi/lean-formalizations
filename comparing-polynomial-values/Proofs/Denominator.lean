module

public import Proofs.Comparison
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A rational function with infinitely many integral values is a polynomial. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {A B P : ℚ[X]}

def Value (A B : ℚ[X]) (n m : ℕ) :=
  B.eval (n:ℚ) ≠ 0 ∧ A.eval (n:ℚ) = B.eval (n:ℚ)*m

def ManyValues (A B : ℚ[X]) :=
  ∃ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ Value A B n m

lemma rat_eval (P : ℤ[X]) (n : ℕ) : (ratPoly P).eval (n:ℚ) = (↑(P.eval (n:ℤ)):ℚ) := by
  simpa only [ratPoly,Int.coe_castRingHom,Int.cast_natCast] using
    eval_map_apply (p:=P) (Int.castRingHom ℚ) (n:ℤ)

lemma rat_positive (h : 0 < P.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0 < P.eval (n:ℚ) := by
  obtain ⟨D,d,F,eq⟩ := common_denom P
  have f : 0 < F.leadingCoeff := by
    have e := congrArg Polynomial.leadingCoeff eq
    rw [show (ratPoly F).leadingCoeff = _ from leadingCoeff_map_of_injective
      (f:=Int.castRingHom ℚ) Int.cast_injective F,leadingCoeff_mul,leadingCoeff_C] at e
    change (F.leadingCoeff:ℚ) = _ at e
    have : 0 < (F.leadingCoeff:ℚ) := by rw [e];positivity
    exact_mod_cast this
  filter_upwards [translate_coefficient f 0 (Nat.zero_le _)] with n hn
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add] at hn
  have p : 0 < (ratPoly F).eval (n:ℚ) := by rw [rat_eval];exact_mod_cast hn
  rw [eq,eval_mul,eval_C] at p
  exact pos_of_mul_pos_right p (by positivity)

lemma rat_nonzero (h : P ≠ 0) : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≠ 0 := by
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr h) with l|l
  · filter_upwards [rat_positive (P:=-P) (by rw [leadingCoeff_neg];linarith)] with n hn
    rw [eval_neg] at hn;linarith
  exact (rat_positive l).mono fun _ hh => hh.ne'

lemma rat_grow (h : 0 < P.leadingCoeff) (d : 0 < P.natDegree) (x : ℚ) :
    ∀ᶠ n : ℕ in atTop, x < P.eval (n:ℚ) := by
  have p : 0 < (P + C (-x)).leadingCoeff := by
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree (by rw [natDegree_C];exact d))]
    exact h
  filter_upwards [rat_positive p] with n hn
  rw [eval_add,eval_C] at hn;linarith

lemma ManyValues.nz (h : ManyValues A B) : B ≠ 0 := by
  obtain ⟨n,m,_,hn,_⟩ := h.exists
  intro e;rw [e,eval_zero] at hn;contradiction

lemma remove_denominator (many : ManyValues A B) : ∃ P : ℚ[X], A = B*P := by
  let R := A%B
  let P := A/B
  have recEq : R + B*P = A := EuclideanDomain.mod_add_div _ _
  refine ⟨P,?_⟩
  suffices z : R = 0 by rw [z,zero_add] at recEq;exact recEq.symm
  by_contra rn
  have bn := many.nz
  have lt := natDegree_lt_natDegree rn (degree_mod_lt A bn)
  obtain ⟨D,hd,F,e⟩ := common_denom P
  have bb : 0 < (B^2 + -(C ((D:ℚ)^2)*R^2)).leadingCoeff := by
    rw [leadingCoeff_add_of_degree_lt',leadingCoeff_pow]
    · exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr bn)
    apply degree_lt_degree
    rw [natDegree_neg,natDegree_C_mul (by positivity),natDegree_pow,natDegree_pow]
    omega
  obtain ⟨n,⟨m,_,b,val⟩,nr,pos⟩ := (many.and_eventually ((rat_nonzero rn).and (rat_positive bb))).exists
  rw [←recEq,eval_add,eval_mul] at val
  have ev := rat_eval F n
  rw [e,eval_mul,eval_C] at ev
  let z := (D:ℤ)*m-F.eval (n:ℤ)
  have he : (D:ℚ)*R.eval (n:ℚ) = B.eval (n:ℚ)*(z:ℚ) := by
    unfold z
    push_cast
    linear_combination (D:ℚ)*val-B.eval (n:ℚ)*ev
  have zn : z ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,mul_zero] at he
    exact (mul_ne_zero (by positivity : (D:ℚ) ≠ 0) nr) he
  have sq : (1:ℚ) ≤ (z:ℚ)^2 := by
    have q : 1 ≤ z^2 := by have := sq_pos_of_ne_zero zn;omega
    exact_mod_cast q
  rw [eval_add,eval_neg,eval_mul,eval_C,eval_pow,eval_pow,←mul_pow,he,mul_pow] at pos
  linarith [le_mul_of_one_le_right (sq_nonneg (B.eval (n:ℚ))) sq]

lemma as_polynomial (many : ManyValues A B) (nc : ¬∃ c : ℚ, A = B*C c) :
    ∃ P : ℚ[X], A = B*P ∧ 0 < P.natDegree ∧ 0 < P.leadingCoeff ∧
      ∃ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ P.eval (n:ℚ) = m := by
  obtain ⟨P,eq⟩ := remove_denominator many
  have gd : 0 < P.natDegree := by
    by_contra! h
    exact nc ⟨P.coeff 0,eq.trans (congrArg (B*·) (eq_C_of_natDegree_eq_zero (by omega)))⟩
  have freq : ∃ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ P.eval (n:ℚ) = m := by
    refine many.mono ?_
    rintro n ⟨m,h,b,e⟩
    rw [eq,eval_mul] at e
    exact ⟨m,h,mul_left_cancel₀ b e⟩
  refine ⟨P,eq,gd,?_,freq⟩
  have ne := leadingCoeff_ne_zero.mpr (show P ≠ 0 by intro h;rw [h,natDegree_zero] at gd;omega)
  by_contra! h
  obtain ⟨n,⟨m,hm,e⟩,p⟩ := (freq.and_eventually
    (rat_positive (P:=-P) (by rw [leadingCoeff_neg]; exact neg_pos.mpr (lt_of_le_of_ne h ne)))).exists
  rw [eval_neg,e] at p
  linarith [Nat.cast_nonneg (α:=ℚ) m]

end PolyPowers
