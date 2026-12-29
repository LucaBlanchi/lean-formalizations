module

public import Proofs.Representation
import Mathlib.FieldTheory.Finite.Basic

/-! Control of the prime-to-p part of the order, in a form that also
applies to arbitrary finite cardinalities coprime to p. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical

variable {p q : ℕ}

lemma ord_growth [Fact p.Prime] (hq : 1 < q) (co : q.Coprime p) (m d : ℕ)
    (lt : q^(p^m*(p-1)) < p^(d+1)) :
    p^m ∣ orderOf (q : ZMod (p^(d+1))) := by
  have hp := (Fact.out : p.Prime)
  have dv : orderOf (q : ZMod (p^(d+1))) ∣ p^d*(p-1) := by
    rw [←Nat.totient_prime_pow_succ hp d,orderOf_dvd_iff_pow_eq_one,←Nat.cast_pow,←Nat.cast_one
      (R:=ZMod (p^(d+1))),ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.pow_totient (co.pow_right _)
  obtain ⟨a,b,ha,hb,e⟩ := Nat.dvd_mul.mp dv
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  by_cases hk : m ≤ k
  · rw [←e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _
  have dv' : orderOf (q : ZMod (p^(d+1))) ∣ p^m*(p-1) := by
    rw [←e]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) hb
  rw [orderOf_dvd_iff_pow_eq_one,←Nat.cast_pow,←Nat.cast_one
    (R:=ZMod (p^(d+1))),ZMod.natCast_eq_natCast_iff] at dv'
  have one := Nat.one_lt_pow (n:=p^m*(p-1)) (Nat.mul_pos (pow_pos hp.pos _)
    (Nat.sub_pos_of_lt hp.one_lt)).ne' hq
  exact False.elim (one.ne' (dv'.eq_of_lt_of_lt lt (one.trans lt)))

lemma ord_eventually [Fact p.Prime] (hq : 1 < q) (co : q.Coprime p) (m : ℕ) :
    ∃ d, p^m ∣ orderOf (q : ZMod (p^(d+1))) :=
  ⟨q^(p^m*(p-1)),ord_growth hq co _ _ (lt_trans (Nat.lt_succ_self _)
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))⟩

end NonNormalTower
