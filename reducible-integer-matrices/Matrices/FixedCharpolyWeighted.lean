module

public import Matrices.FixedCharpolyCount
public import Matrices.WeightedBox

@[expose] public section


namespace Matrices
open Finset

theorem weighted_offDiagonal_box {n : ℕ} (a : Fin n → ℝ) {T D M : ℝ}
    (ha : ∀ i, 0 < a i) (hM : ∀ i j, i < j → a i/a j ≤ M)
    (hT : 1 ≤ T) (hD : 1 ≤ D) :
    (∏ i, ∏ j with i<j, a i/a j) *
      (∏ i, ∏ j, (if i=j then 1 else 1+D*T*(a j/a i))) ≤
    ∏ i, ∏ j with i<j, ((M+D)*(1+D)*T^2*max (1/T) (a i/a j)) := by
  have ho : (∏ i, ∏ j, (if i=j then 1 else 1+D*T*(a j/a i))) =
      ∏ i, ∏ j with i<j, ((1+D*T*(a j/a i))*(1+D*T*(a i/a j))) := by
    rw [pair_product]
    simp only [ite_true,prod_const,one_pow,one_mul]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j hj
    have hl := (mem_filter.mp hj).2
    simp only [ite_eq_right hl.ne,ite_eq_right hl.ne']
  have hf : (∏ i, ∏ j, (1+D*T*(a j/a i))) =
      (1+D*T)^n * (∏ i, ∏ j, (if i=j then 1 else 1+D*T*(a j/a i))) := by
    rw [pair_product,ho]
    simp [div_self (ha _).ne']
  have h := weighted_box a ha hM hT hD
  rw [hf,mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (1+D*T)^n)).mp (by
    simpa only [mul_comm ((1+D*T)^n)] using h)

theorem pair_power {n : ℕ} {T : ℝ} (hT : 0 < T) :
    (∏ i : Fin n, ∏ _j with i<_j, T^2) = T^(n^2-n) := by
  have h := pair_product (fun _ _ : Fin n => T)
  simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul,← sq] at h
  have hn : n ≤ n^2 := by nlinarith
  apply mul_left_cancel₀ (pow_pos hT n).ne'
  calc
    _ = T^(n^2) := by simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul] using h.symm
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hn]

/-- The diagonal saving preserves all internal gap weights. -/
theorem fixed_charpoly_weighted_count {n : ℕ} (a : Fin n → ℝ) {T D M : ℝ}
    (ha : ∀ i, 0 < a i) (hM : ∀ i j, i<j → a i/a j ≤ M)
    (hT : 1 ≤ T) (hD : 1 ≤ D) (p : Polynomial ℚ)
    (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hchar : ∀ A ∈ s, (A.map (Int.castRingHom ℚ)).charpoly = p)
    (hbox : ∀ A ∈ s, ∀ i j, |(A i j : ℝ)| ≤ D*T*(a j/a i)) :
    (∏ i, ∏ j with i<j, a i/a j) * (s.card : ℝ) ≤
      (n^n : ℕ) * (∏ i : Fin n, ∏ _j with i<_j, ((M+2*D)*(1+2*D))) *
      T^(n^2-n) * ∏ i, ∏ j with i<j, max (1/T) (a i/a j) := by
  have hc := fixed_charpoly_box_card p s hchar (fun i j => D*T*(a j/a i))
    (fun i j => by have hi := ha i; have hj := ha j; positivity) hbox
  have hr : (∏ i, ∏ j, (if i=j then 1 else 1+2*(D*T*(a j/a i)))) =
      ∏ i, ∏ j, (if i=j then 1 else 1+(2*D)*T*(a j/a i)) := by
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    ring
  rw [hr] at hc
  have hj : 0 ≤ ∏ i, ∏ j with i<j, a i/a j :=
    prod_nonneg fun i _ => prod_nonneg fun j _ => (div_pos (ha i) (ha j)).le
  have h := mul_le_mul_of_nonneg_left hc hj
  have hh : (∏ i, ∏ j with i<j, a i/a j) * ((n^n : ℕ) : ℝ) =
      ((n^n : ℕ) : ℝ) * (∏ i, ∏ j with i<j, a i/a j) := mul_comm _ _
  rw [← mul_assoc, hh, mul_assoc] at h
  refine h.trans ?_
  have hw := weighted_offDiagonal_box a ha hM hT (show 1 ≤ 2*D by linarith)
  have hp := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (n^n))
  refine hp.trans_eq ?_
  simp only [prod_mul_distrib]
  rw [pair_power (by linarith : 0 < T)]
  ring

end Matrices
