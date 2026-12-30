module

public import Proofs.Cost.Quantitative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit bounds on the number of short profiles. -/
@[expose] public noncomputable section
namespace AMC.Cost

lemma required_bound (c m k : ℕ) :
    required c m k + c + 4 ≤ 2^(m+1)*(k+c+4) := by
  induction m generalizing k with
  | zero => rw [required];omega
  | succ m ih =>
    rw [required]
    refine (ih _).trans_eq ?_
    rw [pow_succ (2:ℕ) (m+1)];ring

lemma limit_bound {C A : ℕ} (size : 64*(C+2) ≤ A) : limit C ≤ A^(12*A) := by
  have two : 2 ≤ A := by omega
  have pa : 0 < A := by omega
  have m : budget C+1 ≤ A := by unfold budget;omega
  have n : budget C*3+1 ≤ A := by unfold budget;omega
  have k : stride C+(C+1)+1 ≤ A := by unfold stride budget;omega
  have sp : spacing C+1 ≤ A^(A+1) := by
    refine le_trans (show spacing C+1 ≤ 2^(3*budget C+1)*(C+2+C+4) from
      (show spacing C+1 ≤ required C (3*budget C) (C+2)+C+4 by unfold spacing;omega).trans
        (required_bound _ _ _)) ?_
    rw [pow_succ A A]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left two _).trans
      (Nat.pow_le_pow_right pa (by omega))) (by omega)
  have shapeB : Fintype.card (Shape (budget C)) ≤ A*A^(3*A) := by
    rw [shape_card, pow_mul]
    refine Nat.mul_le_mul m ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right
      (by positivity) (show budget C ≤ A by omega)))
    rw [pow_succ',sq]
    exact Nat.mul_le_mul two (Nat.mul_le_mul m m)
  have b : budget C*3*(stride C+(C+1))+1 ≤ A^2 := by
    have := Nat.mul_le_mul n k
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at this
    rw [sq];omega
  unfold limit samples costBound
  refine (Nat.mul_le_mul shapeB (Nat.mul_le_mul
    ((Nat.pow_le_pow_left b _).trans (Nat.pow_le_pow_right
      (by positivity) (show budget C*3 ≤ A by omega))) sp)).trans ?_
  rw [←pow_succ',←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right pa (by omega)

def cap (K B : ℕ) := tower ((K*B)^(K*B))

lemma room {B : ℕ} (hb : 2 ≤ B) :
    limit (2*B) + B ≤ (4096*B)^(4096*B) := by
  let A := 256*B
  have a : 64*(2*B+2) ≤ A := by unfold A;omega
  have m := limit_bound a
  have pa : 2 ≤ A := by omega
  have v : B ≤ A^(12*A) := (show B ≤ A by omega).trans (Nat.le_self_pow (by omega) _)
  have s : limit (2*B) + B ≤ A^(12*A+1) := by
    rw [pow_succ']
    exact (by omega : limit (2*B)+B ≤ 2*A^(12*A)).trans (Nat.mul_le_mul_right _ pa)
  refine s.trans ((Nat.pow_le_pow_left (by unfold A;omega : A ≤ 4096*B) _).trans
    (Nat.pow_le_pow_right (by omega) (by unfold A;omega)))

end AMC.Cost
