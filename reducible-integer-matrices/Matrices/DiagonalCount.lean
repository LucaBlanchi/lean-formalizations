module

public import Matrices.MatrixBox
public import Matrices.WeightedBox

@[expose] public section


open Finset
namespace Matrices

theorem diagonal_count {n : ℕ} (a : Fin n → ℝ) {T D M : ℝ} (ha : ∀ i, 0 < a i)
    (hM : ∀ i j, i < j → a i / a j ≤ M) (hT : 1 ≤ T) (hD : 1 ≤ D)
    (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hs : ∀ B ∈ s, ∀ i j, |(B i j : ℝ)| ≤ D*T*(a j / a i)) :
    (∏ i, ∏ j with i < j, a i / a j) * (s.card : ℝ) ≤
    ((1+2*D)^n * ∏ i : Fin n, ∏ _j with i < _j, ((M+2*D)*(1+2*D))) *
    T^(n^2) * ∏ i, ∏ j with i < j, max (1/T) (a i / a j) := by
  have hc := matrix_box_card s (fun i j => D*T*(a j / a i))
    (fun i j => by have hi := ha i; have hj := ha j; positivity) hs
  simp only [← mul_assoc] at hc
  refine (mul_le_mul_of_nonneg_left hc (prod_nonneg fun i _ =>
    prod_nonneg fun j _ => (div_pos (ha i) (ha j)).le)).trans ?_
  refine (weighted_box a ha hM hT (show 1 ≤ 2*D by linarith)).trans ?_
  have hnn : 0 ≤ ∏ i, ∏ j with i < j,
      ((M+2*D)*(1+2*D)*T^2*max (1/T) (a i / a j)) := by
    refine prod_nonneg fun i _ => prod_nonneg fun j hj => ?_
    have hm := (div_pos (ha i) (ha j)).trans_le (hM i j (mem_filter.mp hj).2)
    have hi := ha i
    have hj' := ha j
    positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+2*D*T ≤ (1+2*D)*T by linarith) n) hnn).trans ?_
  have he := pair_product (fun _ _ : Fin n => T)
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← sq] at he
  rw [he, mul_pow]
  simp only [prod_mul_distrib, prod_const, ← pow_mul]
  exact le_of_eq (by ring)
end Matrices
