module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open MvPolynomial Finset
open scoped NNRat

theorem large_good_count {p m d : ℕ} [Fact p.Prime] (hp : 2*d ≤ p)
    (Q : MvPolynomial (Fin m) (ZMod p)) (hd' : Q.totalDegree ≤ d) (hn : Q ≠ 0) :
    p^m ≤ 2 * (univ.filter (fun x : Fin m → ZMod p =>
      eval x Q ≠ 0)).card := by
  let s := univ.filter (fun x : Fin m → ZMod p => eval x Q = 0)
  have he := schwartz_zippel_totalDegree hn univ
  rw [Fintype.piFinset_univ,card_univ,ZMod.card] at he
  change (s.card : ℚ≥0)/(p:ℚ≥0)^m ≤ (Q.totalDegree:ℚ≥0)/p at he
  have ht : 0 < (p:ℚ≥0) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h₁ : s.card*p ≤ Q.totalDegree*p^m := by
    exact_mod_cast (div_le_div_iff₀ (pow_pos ht _) ht).mp he
  have h₂ : 2*s.card ≤ p^m := by
    apply Nat.le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
    rw [mul_assoc,mul_comm (p^m)]
    exact (Nat.mul_le_mul_left 2 h₁).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 hd').trans hp))
  simp only [ne_eq]
  have hu := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → ZMod p)))
    (fun x => eval x Q = 0)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hu
  unfold s at h₂
  omega

end
end Matrices.LocalOrder
