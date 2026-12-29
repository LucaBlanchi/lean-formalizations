module

public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ZeroSeminorm
namespace Digits
open scoped commutatorElement

variable {L : Type*} [Group L]

/-- At the first digit other than three take z or t for digits zero and one,
respectively. This works over the negative integers as well. -/
def letters (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (j : ℤ) : L :=
  if _h : j % b = 3 then letters b hb (z ∘ Nat.succ) (t ∘ Nat.succ) (j/b)
  else if j % b = 0 then z 0 else if j % b = 1 then t 0 else 1
termination_by j.natAbs
decreasing_by
  have he := Int.emod_add_mul_ediv j b
  rw [_h] at he
  by_cases hn : 0 ≤ j/b
  · have : j/b < j := by nlinarith
    omega
  · have : j < j/b := by nlinarith [show j/b ≤ -1 by omega]
    omega

def position (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => 3 + b * position b n

theorem position_succ (b : ℤ) (hb : 5 ≤ b) (j : ℤ) (n : ℕ) :
    j ≡ position b (n+1) [ZMOD b^(n+2)] ↔
      j % b = 3 ∧ j/b ≡ position b n [ZMOD b^(n+1)] := by
  rw [position,pow_succ']
  have he := Int.emod_add_mul_ediv j b
  constructor
  · intro h
    have hj : j%b = 3 := by
      have hh := h.of_dvd (dvd_mul_right b (b^(n+1)))
      change j%b = (3+b*position b n)%b at hh
      rwa [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (show (0:ℤ) ≤ 3 by decide) (by omega)] at hh
    rw [hj] at he
    refine ⟨hj, Int.ModEq.mul_left_cancel' (show b ≠ 0 by omega) ?_⟩
    rw [← he] at h
    exact Int.ModEq.add_left_cancel (Int.ModEq.refl 3) h
  · rintro ⟨hj,hq⟩
    rw [hj] at he
    rw [← he]
    exact Int.ModEq.add_left 3 hq.mul_left'

theorem initial (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (j : ℤ) :
    ⁅letters b hb z t j,letters b hb z t (j-1)⁆ =
      if j%b = 1 then ⁅t 0,z 0⁆ else 1 := by
  have h1 : (1:ℤ)%b = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  by_cases ha : j%b = 1
  · have hh : (j-1)%b = 0 := by rw [Int.sub_emod,h1,ha,sub_self,Int.zero_emod]
    rw [letters,letters.eq_1 b hb z t (j-1)]
    simp [ha,hh]
  rw [ite_eq_right ha]
  by_cases hc : j%b = 0
  · have hh : (j-1)%b = b-1 := by
      rw [Int.sub_emod,h1,hc,show (0:ℤ)-1=b-1-b*1 by ring,Int.sub_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [letters.eq_1 b hb z t (j-1)]
    simp [hh,show b-1 ≠ 0 by omega,show b-1 ≠ 1 by omega,show b-1 ≠ 3 by omega]
  by_cases hd : j%b = 3
  · have hh : (j-1)%b = 2 := by
      rw [Int.sub_emod,h1,hd]
      exact Int.emod_eq_of_lt (by decide) (by omega)
    rw [letters.eq_1 b hb z t (j-1)]
    simp [hh]
  rw [letters.eq_1 b hb z t j]
  simp [ha,hc,hd]

/-- The commutator with the shift by b^n is supported on exactly one residue
class modulo b^(n+1) and has a constant value there. -/
theorem pulse (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (j : ℤ) (n : ℕ) :
    ⁅letters b hb z t j,letters b hb z t (j-b^n)⁆ =
      if j ≡ position b n [ZMOD b^(n+1)] then ⁅t n,z n⁆ else 1 := by
  induction n generalizing z t j with
  | zero =>
    simp only [Nat.zero_add,pow_zero,pow_one,position,Int.ModEq,Int.emod_eq_of_lt
      (show (0:ℤ) ≤ 1 by decide) (show 1 < b by omega)]
    exact initial b hb z t j
  | succ n ih =>
    simp only [position_succ b hb]
    rw [letters.eq_1 b hb z t j, letters.eq_1 b hb z t (j-b^(n+1)), pow_succ' b n,
      Int.sub_mul_emod_self_left, Int.sub_mul_ediv_left j _ (by omega)]
    by_cases h : j%b = 3
    · simp only [h, ↓reduceDIte,true_and]
      rw [← pow_succ' b n]
      exact ih (z ∘ Nat.succ) (t ∘ Nat.succ) (j/b)
    · simp [h]

end Digits
end ZeroSeminorm
