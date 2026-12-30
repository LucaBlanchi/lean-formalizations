module

public import Proofs.Cost.LogRate
public import Proofs.Seven
public import Proofs.Subtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Positivity

/-! Explicit lower rate for the one-step gain, already with seven ones.
The count of exceptional heights also applies to the predecessor. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Polynomial Filter Finset

def sevenPoly : ℤ[X] := X^4+C 2*X^3-C 2*X^2+C 4*X+C 4

lemma seven_data : sevenPoly.Monic ∧ sevenPoly.natDegree = 4 ∧ ¬PositiveCoeffs sevenPoly := by
  let R : ℤ[X] := C 2*X^3-C 2*X^2+C 4*X+C 4
  have d : R.natDegree ≤ 3 := by
    unfold R
    compute_degree!
  have l : R.natDegree < (X^4:ℤ[X]).natDegree := by rw [natDegree_pow,natDegree_X];omega
  rw [show sevenPoly = X^4+R by unfold sevenPoly R;ring]
  refine ⟨(monic_X.pow 4).add_of_left (degree_lt_degree l),?_,?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt l,natDegree_pow,natDegree_X,mul_one]
  intro e
  have := e 2
  norm_num [R,coeff_X_pow,coeff_X,coeff_C,coeff_C_mul] at this

lemma seven_value (t : ℕ) : input sevenPoly t = quartic 2 (tower t) := by
  have z := quartic_eq (Or.inr rfl : 2=1 ∨ 2=2) (tower_big t)
  zify at z
  have l : sevenPoly.eval (tower t:ℤ) = quartic 2 (tower t) := by
    simp only [sevenPoly,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
    linarith
  rw [input,l,Int.toNat_natCast]

lemma few_heights {p : ℤ[X]} (hp : p.Monic) (hd : 0 < p.natDegree) (bad : ¬PositiveCoeffs p)
    (C : ℕ) (S : Finset ℕ) (big : ∀ t ∈ S, 2*weight p+4 ≤ t)
    (small : ∀ t ∈ S, length (input p t) ≤ t+C) :
    S.card ≤ limit C := by
  by_contra! h
  obtain ⟨t,ht,c⟩ := quantitative_reject hp hd bad C S big h
  exact c.not_ge (small _ ht)

lemma seven_witness : ∀ᶠ B : ℕ in atTop, ∃ n : ℕ, 1 < n ∧ n ≤ cap 4096 B ∧
    (Nat.digits 2 (n^2)).sum = 7 ∧ length (n^2)+B < length n := by
  obtain ⟨K,hK⟩ := fast_seven
  obtain ⟨hp,hd,neg⟩ := seven_data
  let N := 2*weight sevenPoly + 4
  filter_upwards [eventually_ge_atTop (N+K+4)] with B hB
  have hN : 4 ≤ N := by unfold N;omega
  obtain ⟨t,ht,c⟩ := quantitative_reject hp (by omega) neg (2*B) (Icc N (N+limit (2*B)))
    (fun _ hi => (mem_Icc.mp hi).1) (by rw [Nat.card_Icc];omega)
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  rw [seven_value] at c
  have e := quartic_large (Or.inr rfl : 2=1 ∨ 2=2) (tower_big t)
  have l := Nat.le_self_pow (by decide : 4 ≠ 0) (tower t)
  have u : quartic 2 (tower t) ≤ tower (t+3) := by
    have big : 4 ≤ tower t := (show 4 ≤ t by omega).trans (tower_strict.id_le _)
    have z := quartic_bound (Or.inr rfl : 2=1 ∨ 2=2) big
    rw [tower_add]
    refine z.trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 2^3)))
    have sq := Nat.pow_le_pow_right (by omega : 0 < tower t) (by decide : 3 ≤ 4)
    rw [show 5 = 4+1 by rfl,pow_succ _ 4]
    nlinarith
  refine ⟨quartic 2 (tower t),by have := tower_big t;omega,?_,seven_bits (by omega),?_⟩
  · exact u.trans (tower_mono ((by omega : t+3 ≤ limit (2*B)+B).trans (room (by omega))))
  have := hK t
  omega

lemma maximum_lower : ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, 1 < n ∧ (n:ℝ) ≤ x ∧
    (Nat.digits 2 (n^2)).sum = 7 ∧
    (length (n^2):ℝ) + (log3 x / Real.logb 2 (log3 x)) / 16384 ≤ length n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp seven_witness
  filter_upwards [eventually_ge_atTop (cap 4096 (N+2):ℝ)] with x hx
  obtain ⟨k,hk,le,lt⟩ := next_cap (by decide : 0 < 4096) (by omega : 2 ≤ N+2) x hx
  obtain ⟨n,hn,ns,bits,c⟩ := hN k (by omega)
  have r := (rate_window (by decide : 0 < 4096) (by omega : 2 ≤ k) le lt).2
  refine ⟨n,hn,(by exact_mod_cast ns : (n:ℝ) ≤ ↑(cap 4096 k)).trans le,bits,?_⟩
  have cc : (length (n^2):ℝ)+k < length n := by exact_mod_cast c
  norm_num at r
  linarith

end AMC.Cost
