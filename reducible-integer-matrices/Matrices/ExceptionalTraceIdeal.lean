module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Trace.Defs

@[expose] public section

namespace Matrices

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- In a Dedekind domain, if all elements of an ideal I that lie in p
also lie in p times its radical, then I is contained in p. -/
theorem exceptional_ideal_descent (I P : Ideal A) (hp : P ≠ ⊥)
    (h : ∀ x ∈ I, x ∈ P → x ∈ P * P.radical) : I ≤ P := by
  have hj : 0 < P.radical := lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hp) Ideal.le_radical
  obtain ⟨n,hn⟩ := Ideal.exists_radical_pow_le_of_fg P P.radical.fg_of_isNoetherianRing
  have hs : I * P.radical ^ n ≤ P := Ideal.mul_le_right.trans hn
  clear hn
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    apply ih
    rw [pow_succ, ← mul_assoc] at hs
    apply (mul_le_mul_iff_right₀ hj).mp
    rw [mul_comm P.radical, mul_comm P.radical]
    intro x hx
    exact h x (Ideal.mul_le_left (Ideal.mul_le_left hx)) (hs hx)

variable (A)

def exceptionalTraceIdeal (a : ℤ) : Ideal A where
  carrier := {x | ∀ y, a ∣ Algebra.trace ℤ A (x*y)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z
    rw [add_mul,map_add]
    exact dvd_add (hx z) (hy z)
  smul_mem' := by
    intro c x hx y
    rw [smul_eq_mul, mul_comm c, mul_assoc]
    exact hx _

variable {A}

/-- Multiplication by one extra p in the trace condition forces actual
divisibility by p, using only nilpotence at the previous level. -/
theorem exceptional_trace_descent [CharZero A] {a p : ℤ} (hp : p ≠ 0)
    (h : ∀ x ∈ exceptionalTraceIdeal A a, ∃ n : ℕ, (p:A) ∣ x ^ n) :
    ∀ x ∈ exceptionalTraceIdeal A (p*a), (p:A) ∣ x := by
  let P := Ideal.span ({(p:A)} : Set A)
  have he : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Int.cast_ne_zero.mpr hp)
  suffices hh : exceptionalTraceIdeal A (p*a) ≤ P from fun x hx =>
    Ideal.mem_span_singleton.mp (hh hx)
  apply exceptional_ideal_descent _ _ he
  intro x hx hxp
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hxp
  apply Ideal.mul_mem_mul (Ideal.subset_span (by simp))
  have hz : z ∈ exceptionalTraceIdeal A a := by
    intro y
    have hh := hx y
    rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul] at hh
    exact (mul_dvd_mul_iff_left hp).mp hh
  obtain ⟨n,hn⟩ := h z hz
  exact ⟨n,Ideal.mem_span_singleton.mpr hn⟩

end Matrices
