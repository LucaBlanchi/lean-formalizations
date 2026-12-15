module

public import Matrices.SieveHalfSpacing

@[expose] public section

namespace Matrices

open Finset

lemma rational_separation {p q a b H : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hh : p*q ≤ H) (ha : a ∈ Ico 1 p) (hb : b ∈ Ico 1 q)
    (hne : ¬(p = q ∧ a = b)) (z : ℤ) :
    1 ≤ |(H:ℝ) * (a / (p:ℝ) - b / (q:ℝ) + z)| := by
  obtain ⟨ha, ha'⟩ := mem_Ico.mp ha
  obtain ⟨hb, hb'⟩ := mem_Ico.mp hb
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hne' : (a:ℤ)*q - b*p + z*p*q ≠ 0 := by
    intro he
    have hz : z = 0 := by
      have h1 : (a:ℤ)*q < p*q := by exact_mod_cast Nat.mul_lt_mul_of_pos_right ha' hq0
      have h2 : (b:ℤ)*p < p*q := by
        rw [mul_comm (p:ℤ)]
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hb' hp0
      rcases lt_trichotomy z 0 with hz|hz|hz
      · have : z ≤ -1 := by omega
        nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ (p:ℤ)*q by positivity),
          show 0 ≤ (b:ℤ)*p by positivity]
      · exact hz
      · have : 1 ≤ z := by omega
        nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ (p:ℤ)*q by positivity),
          show 0 ≤ (a:ℤ)*q by positivity]
    rw [hz, zero_mul, zero_mul, add_zero, sub_eq_zero] at he
    have h' : a*q = b*p := by exact_mod_cast he
    have hpq : p ∣ q := (hp.dvd_mul.mp (show p ∣ a*q by rw [h']; exact dvd_mul_left _ _)).resolve_left
      (Nat.not_dvd_of_pos_of_lt ha ha')
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    subst q
    exact hne ⟨rfl, Nat.eq_of_mul_eq_mul_right hp0 h'⟩
  have h0 : (1:ℝ) ≤ |(a:ℝ)*q - b*p + z*p*q| := by exact_mod_cast Int.one_le_abs hne'
  rw [show (a:ℝ)*q - b*p + z*p*q =
    ((p:ℝ)*q) * (a / (p:ℝ) - b / (q:ℝ) + z) by field_simp,
    abs_mul, abs_of_nonneg (show 0 ≤ (p:ℝ)*q by positivity)] at h0
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (H:ℝ) by positivity)]
  exact h0.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (abs_nonneg _))

def sieveFractions (P : Finset ℕ) := P.sigma (fun p => Ico 1 p)

lemma sieveFractions_separated {P : Finset ℕ} {H : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p^2 ≤ H) :
    SieveSeparated H (fun x : ↥(sieveFractions P) => (x.val.2:ℝ)/x.val.1) := by
  rintro ⟨⟨p,a⟩,hpa⟩ ⟨⟨q,b⟩,hqb⟩ h z
  obtain ⟨hp',ha⟩ := mem_sigma.mp hpa
  obtain ⟨hq',hb⟩ := mem_sigma.mp hqb
  obtain ⟨h1,h2⟩ := hp p hp'
  obtain ⟨h3,h4⟩ := hp q hq'
  apply rational_separation h1 h3 (by rcases le_total p q with h|h <;> nlinarith) ha hb _ z
  rintro ⟨he,hf⟩
  apply h
  change a = b at hf
  subst q b
  rfl

end Matrices
