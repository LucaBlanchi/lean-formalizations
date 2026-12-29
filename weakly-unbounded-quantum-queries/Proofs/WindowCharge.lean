module

public import Proofs.Pieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Summing the Schur bounds over the free prefixes. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} {W : Type} [Fintype W] (L : Form V)


theorem capped {C x a b A B i j : ℝ} (hc : 0 ≤ C) (hi : 0 < i) (hj : 0 < j)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : 2*(a*b) ≤ A+B) (hl : x ≤ C*(a*b)/i) (hr : x ≤ C*(b*a)/j) :
    2*x ≤ C*(A/i+B/j) := by
  rcases le_total i j with ht|ht
  · have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) hj.le
    rw [mul_comm b a] at hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left
      (div_le_div_of_nonneg_left ha hi ht) (B/j)) hc)
    rw [←add_div,←mul_div_assoc]
    refine le_trans ?_ hh
    rw [mul_left_comm C, mul_div_assoc];exact mul_le_mul_of_nonneg_left hr (by norm_num)
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) hi.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
    (div_le_div_of_nonneg_left hb hj ht) (A/i)) hc)
  rw [←add_div,←mul_div_assoc]
  refine le_trans ?_ hh
  rw [mul_left_comm C, mul_div_assoc];exact mul_le_mul_of_nonneg_left hl (by norm_num)

theorem pair_charge (P Q : Pieces r s q V W) (a : Fin r → V) (i : Free r V)
    (h : 6*s ≤ Fintype.card V) :
    let j := toggle (acc a)+i
    2*(pairSum L P Q a i j * 2^(2*s)) ≤
      2^q*(2*Fintype.card (Late s V))*
        (charge i (acc a) (P.u i)+charge j (acc a) (Q.u j)) := by
  intro j
  have he : pairSum L P Q a i j = pairSum L Q P a j i := by
    unfold pairSum
    exact sum_congr rfl fun _ _ => by rw [inner_comm]
  unfold charge
  refine capped (by positivity) (by positivity) (by positivity)
    (mul_nonneg (weight_pos _ _).le (sq_nonneg _))
    (mul_nonneg (weight_pos _ _).le (sq_nonneg _)) (square_bound i (acc a) _ _)
    (rank_bound L P Q a i j h) ?_
  rw [he]
  exact rank_bound L Q P a j i h

theorem pair_total (P Q : Pieces r s q V W) (h : 6*s ≤ Fintype.card V) :
    (∑ a, ∑ i, pairSum L P Q a i (toggle (acc a)+i)) * 2^(2*s) ≤
    2^q*(2*Fintype.card (Late s V))*Real.sqrt (Fintype.card V)^r := by
  let f (z : Fin r → V) := ∑ i, charge i z (P.u i)
  let g (z : Fin r → V) := ∑ i, charge i z (Q.u i)
  have he (z : Fin r → V) : ∑ i, charge (toggle z+i) z (Q.u (toggle z+i)) = g z :=
    Equiv.sum_comp (Equiv.addLeft (toggle z)) (fun i => charge i z (Q.u i))
  have hl := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun i _ =>
    pair_charge L P Q a i h
  simp only [← mul_sum,←sum_mul,sum_add_distrib,he] at hl
  let E := Equiv.ofBijective (acc (r:=r) (V:=V)) acc_inj.bijective_of_finite
  have hf := (E.sum_comp f).le.trans (total_charge P.u P.norm)
  have hg := (E.sum_comp g).le.trans (total_charge Q.u Q.norm)
  let C := (2:ℝ)^q*(2*Fintype.card (Late s V))
  have ht := mul_le_mul_of_nonneg_left (add_le_add hf hg) (show 0 ≤ C by unfold C;positivity)
  have hh := hl.trans ht
  unfold C at hh
  linarith only [hh]

end WeakQueries.Window
