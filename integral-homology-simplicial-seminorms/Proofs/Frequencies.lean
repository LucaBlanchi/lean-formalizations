module

public import Proofs.Wreath
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace ZeroSeminorm.Digits

open scoped commutatorElement

variable {L : Type*} [Group L]

theorem initial_offset (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (j r : ℤ)
    (hr : r ≡ 1 [ZMOD b]) :
    ⁅letters b hb z t j,letters b hb z t (j-r)⁆ =
      if j%b = 1 then ⁅t 0,z 0⁆ else 1 := by
  by_cases h : j%b = 3
  · have h' : (j-r)%b = 2 := by
      have hh := (show j ≡ 3 [ZMOD b] by
        simpa [Int.ModEq,Int.emod_eq_of_lt (show (0:ℤ) ≤ 3 by decide) (show 3 < b by omega)]
          using h).sub hr
      change (j-r)%b = (2:ℤ)%b at hh
      exact Eq.trans hh (Int.emod_eq_of_lt (by decide) (by omega))
    rw [letters.eq_1 b hb z t (j-r)]
    simp [h,h']
  have hh : (j-r)%b = (j-1)%b := (Int.ModEq.refl j).sub hr
  by_cases hc : (j-1)%b = 3
  · have h' : j%b = 4 := by
      have he := Int.emod_add_mul_ediv (j-1) b
      rw [hc] at he
      rw [show j = 4+b*((j-1)/b) by omega,Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by decide) (by omega)
    rw [letters.eq_1 b hb z t j]
    simp [h']
  rw [← initial b hb z t j,letters.eq_1 b hb z t (j-r),letters.eq_1 b hb z t (j-1),hh]
  simp [hc]

theorem pulse_offset (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (j r : ℤ) (n : ℕ)
    (hr : r ≡ b^n [ZMOD b^(n+1)]) :
    ⁅letters b hb z t j,letters b hb z t (j-r)⁆ =
      if j ≡ position b n [ZMOD b^(n+1)] then ⁅t n,z n⁆ else 1 := by
  induction n generalizing z t j r with
  | zero =>
    have hr' : r ≡ 1 [ZMOD b] := by simpa using hr
    rw [initial_offset b hb z t j r hr']
    simp only [Nat.zero_add,pow_one,position,Int.ModEq,Int.emod_eq_of_lt
      (show (0:ℤ) ≤ 1 by decide) (show 1 < b by omega)]
  | succ n ih =>
    have hd : b ∣ r := by
      have hh := hr.of_dvd (dvd_pow_self b (by omega : n+1+1 ≠ 0))
      exact Int.modEq_zero_iff_dvd.mp (hh.trans
        (Int.modEq_zero_iff_dvd.mpr (dvd_pow_self b (by omega))))
    obtain ⟨k,rfl⟩ := hd
    rw [pow_succ' b (n+1),pow_succ' b n] at hr
    have hh := Int.ModEq.mul_left_cancel' (show b ≠ 0 by omega) hr
    simp only [position_succ b hb]
    rw [letters.eq_1 b hb z t j,letters.eq_1 b hb z t (j-b*k),
      Int.sub_mul_emod_self_left,Int.sub_mul_ediv_left j _ (by omega)]
    by_cases h : j%b = 3
    · simp only [h, ↓reduceDIte,true_and]
      exact ih (z ∘ Nat.succ) (t ∘ Nat.succ) (j/b) k (by rwa [pow_succ' b n])
    · simp [h]

theorem silent_offset (b : ℤ) (hb : 8 ≤ b) (z t : ℕ → L) (j r : ℤ)
    (hr : r ≡ 4 [ZMOD b]) :
    ⁅letters b (by omega) z t j,letters b (by omega) z t (j-r)⁆ = 1 := by
  by_cases h : j%b ≤ 3
  · have hh : 3 < (j-r)%b := by
      have hh : (j-r)%b = (j-4)%b := (Int.ModEq.refl j).sub hr
      rw [hh]
      conv => rhs; rw [show j-4=j%b-4+b*(j/b) by have := Int.emod_add_mul_ediv j b;omega,
        Int.add_mul_emod_self_left]
      rw [show j%b-4 = (j%b-4+b)-b*1 by ring,Int.sub_mul_emod_self_left,
        Int.emod_eq_of_lt (by have := Int.emod_nonneg j (show b ≠ 0 by omega);omega) (by omega)]
      have := Int.emod_nonneg j (show b ≠ 0 by omega)
      omega
    rw [letters.eq_1 b _ z t (j-r)]
    simp [show (j-r)%b ≠ 3 by omega,show (j-r)%b ≠ 1 by omega,show (j-r)%b ≠ 0 by omega]
  rw [letters.eq_1 b _ z t j]
  simp [show j%b ≠ 3 by omega,show j%b ≠ 1 by omega,show j%b ≠ 0 by omega]

theorem offset {b c : ℕ} (h : b.Coprime c) (n : ℕ) :
    ∃ r : ℤ, r ≡ (b:ℤ)^n [ZMOD (b:ℤ)^(n+1)] ∧ r ≡ 4 [ZMOD (c:ℤ)] := by
  obtain ⟨r,hr,hc⟩ := Nat.chineseRemainder (h.pow_left (n+1)) (b^n) 4
  exact ⟨r,by exact_mod_cast hr,by exact_mod_cast hc⟩

end ZeroSeminorm.Digits
