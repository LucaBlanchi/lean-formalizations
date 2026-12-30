module
public import Proofs.Permutations.Exit

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}

variable {m : ℕ}

theorem weight (hj : 0 < j) (hj' : 2*j ≤ n) (hm : m^4 ≤ n) :
    (m:ℝ) * (n.choose (j/256) : ℝ)^4 ≤ (8/9:ℝ)^j * n.choose j := by
  let u := (n.choose j : ℝ)
  let a := (n.choose (j/256) : ℝ)
  have h1 : a^8 ≤ u := by
    dsimp [a, u]
    exact_mod_cast sparse_power (l := j/256) (by omega) hj'
  have h2 : (2:ℝ)^j ≤ u := by dsimp [u]; exact_mod_cast middle hj'
  have h3 : (m:ℝ)^4 ≤ u := by
    have hh := grow (l := 1) hj hj'
    rw [Nat.choose_one_right] at hh
    dsimp [u]
    exact_mod_cast hm.trans hh
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have h4 : u ≤ ((8/9:ℝ)^j)^4 * u^2 := by
    have hh : (1:ℝ) ≤ ((8/9:ℝ)^j)^4 * u := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
      exact one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hh hu]
  have h5 : ((m:ℝ) * a^4)^4 ≤ ((8/9:ℝ)^j * u)^4 := by
    calc
      _ = (m:ℝ)^4 * (a^8)^2 := by ring
      _ ≤ u * u^2 := mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h1 2)
        (by positivity) hu
      _ ≤ (((8/9:ℝ)^j)^4 * u^2) * u^2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  exact le_of_not_gt fun h => (pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0)).not_ge h5

end SoficEntropy.Permutations
