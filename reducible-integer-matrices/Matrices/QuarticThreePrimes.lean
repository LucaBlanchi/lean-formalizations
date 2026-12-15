module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Matrices.Quartic

theorem three_primes {X : ℝ} (hX : 54 ≤ X) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ X < p ∧ p < q ∧ q < r ∧ (r:ℝ) ≤ 8*X := by
  have hn : ⌊X⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith : 1 ≤ X)).ne'
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
  obtain ⟨q,hq,h₃,h₄⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  obtain ⟨r,hr,h₅,h₆⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  refine ⟨p,q,r,hp,hq,hr,(Nat.floor_lt (by linarith : 0 ≤ X)).mp h₁,h₃,h₅,?_⟩
  have hh : r ≤ 8 * ⌊X⌋₊ := by omega
  exact (show (r:ℝ) ≤ 8*(⌊X⌋₊:ℝ) by exact_mod_cast hh).trans (by
    linarith [Nat.floor_le (by linarith : 0 ≤ X)])

theorem three_cover {X : ℝ} (hX : 0 ≤ X) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (h₁ : X < p) (h₂ : p < q) (h₃ : q < r) {c : ℤ}
    (hc : c ≠ 0) (hy : |(c:ℝ)| ≤ X^3) :
    ¬(p:ℤ) ∣ c ∨ ¬(q:ℤ) ∣ c ∨ ¬(r:ℤ) ∣ c := by
  by_contra! h
  have hd {l : ℕ} (hl : (l:ℤ) ∣ c) : l ∣ c.natAbs := by
    exact_mod_cast (show (l:ℤ) ∣ (c.natAbs:ℤ) by rw [Int.natCast_natAbs];exact (dvd_abs _ _).mpr hl)
  have he := ((Nat.coprime_primes hp hq).mpr h₂.ne).mul_dvd_of_dvd_of_dvd
    (hd h.1) (hd h.2.1)
  have hm := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hp hr).mpr (h₂.trans h₃).ne,(Nat.coprime_primes hq hr).mpr h₃.ne⟩
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (hm.mul_dvd_of_dvd_of_dvd he (hd h.2.2))
  have hl : (p:ℝ)*q*r ≤ |(c:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hh
  have hpq : (p:ℝ) ≤ q := by exact_mod_cast h₂.le
  have hqr : (q:ℝ) ≤ r := by exact_mod_cast h₃.le
  have hh' : X^3 < (p:ℝ)^3 := pow_lt_pow_left₀ h₁ hX (by decide)
  apply (hl.trans hy).not_gt
  refine hh'.trans_le ?_
  rw [pow_succ,sq]
  gcongr
  exact (h₂.trans h₃).le

end Matrices.Quartic
