module

public import Matrices.UpperCoordinateSplit
public import Matrices.FlagLatticeHeight

@[expose] public section

open Finset Real
namespace Matrices
variable {k l : ℕ}

theorem split_upper_product {M : Type*} [CommMonoid M] (f : Fin (k+l) → Fin (k+l) → M) :
    (∏ i, ∏ j with i < j, f i j) =
    (∏ i : Fin k, ∏ j : Fin k with i < j, f (i.castAdd l) (j.castAdd l)) *
    (∏ i : Fin l, ∏ j : Fin l with i < j, f (Fin.natAdd k i) (Fin.natAdd k j)) *
    ∏ i : Fin k, ∏ j : Fin l, f (i.castAdd l) (Fin.natAdd k j) := by
  rw [← upperPair_product f, ← upperSplitIndex.prod_comp (fun a => f a.val.1 a.val.2),
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, ← mul_assoc,
    ← upperPair_product (fun i j : Fin k => f (i.castAdd l) (j.castAdd l)),
    ← upperPair_product (fun i j : Fin l => f (Fin.natAdd k i) (Fin.natAdd k j))]
  rfl

theorem two_block_cross (a : Fin k → ℝ) (b : Fin l → ℝ) :
    (∏ i, ∏ j, a i / b j) = (∏ i, a i)^l / (∏ j, b j)^k := by
  simp only [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]

theorem two_block_density (a : Fin k → ℝ) (b : Fin l → ℝ) :
    (∏ i, ∏ j with i < j, Fin.append a b i / Fin.append a b j) =
    (∏ i, ∏ j with i < j, a i / a j) * (∏ i, ∏ j with i < j, b i / b j) *
    ((∏ i, a i)^l / (∏ j, b j)^k) := by
  rw [split_upper_product (fun i j => Fin.append a b i / Fin.append a b j), ← two_block_cross]
  simp

theorem two_block_log_density_le (t : Fin (k+l) → ℝ) {D : ℝ} (hd : |∑ i, t i| ≤ D) :
    (∏ i, exp (t i))^(k+l) * (∏ i, ∏ j with i < j, exp (t i) / exp (t j)) ≤
    exp (((k+l : ℕ) : ℝ) * D) *
      ((∏ i : Fin k, ∏ j : Fin k with i < j, exp (t (i.castAdd l)) / exp (t (j.castAdd l))) *
       (∏ i : Fin l, ∏ j : Fin l with i < j, exp (t (Fin.natAdd k i)) / exp (t (Fin.natAdd k j))) *
       (exp (∑ i : Fin k, t (i.castAdd l))^l / exp (∑ j : Fin l, t (Fin.natAdd k j))^k)) := by
  have he := split_upper_product (fun i j => exp (t i) / exp (t j))
  rw [two_block_cross (fun i => exp (t (i.castAdd l))) (fun j => exp (t (Fin.natAdd k j))),
    ← exp_sum, ← exp_sum] at he
  rw [← he, ← exp_sum, ← exp_nat_mul]
  apply mul_le_mul_of_nonneg_right
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hd) (by positivity))
  · exact prod_nonneg fun i _ => prod_nonneg fun j _ => (div_pos (exp_pos _) (exp_pos _)).le

theorem append_log_density_le (t : Fin k → ℝ) (s : Fin l → ℝ) {D : ℝ}
    (hd : |(∑ i, t i) + ∑ j, s j| ≤ D) :
    (∏ i, exp (Fin.append t s i))^(k+l) *
      (∏ i, ∏ j with i < j, exp (Fin.append t s i) / exp (Fin.append t s j)) ≤
    exp (((k+l : ℕ) : ℝ) * D) *
      ((∏ i, ∏ j with i < j, exp (t i) / exp (t j)) *
       (∏ i, ∏ j with i < j, exp (s i) / exp (s j)) *
       (exp (∑ i, t i)^l / exp (∑ j, s j)^k)) := by
  have h : |∑ i, Fin.append t s i| ≤ D := by simpa [Fin.sum_univ_add] using hd
  simpa using two_block_log_density_le (Fin.append t s) h

end Matrices
