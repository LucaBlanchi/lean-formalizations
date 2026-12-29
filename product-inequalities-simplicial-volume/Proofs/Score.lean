module

public import Proofs.Balanced

@[expose] public section
open Finset Equiv
namespace ProductVolume.Round
noncomputable section
variable {N : ℕ}

def score (t : ℕ) (i j k : Fin N) :=
  let a := signEdge t j k
  let b := signEdge t i k
  let c := signEdge t j i
  2 * tri i j k * a - 2 * tri i j k * b - 2 * tri i j k * c -
    (3 - a*b - a*c + b*c)

theorem score_first (t : ℕ) (i j k : Fin N) : score t i j k = score t j i k := by
  simp only [score]
  rw [(tri_flip i j k).1,se_skew t j i]
  ring

theorem score_last (t : ℕ) (i j k : Fin N) : score t i j k = score t i k j := by
  simp only [score]
  rw [(tri_flip i j k).2.2,se_skew t j k,se_skew t i k,se_skew t j i]
  ring

theorem score_sorted (t : ℕ) (ht : N ≤ 2*t+2) (i j k : Fin N) (ij : i < j) (jk : j < k) :
    score t i j k = 0 := by
  have ik := ij.trans jk
  simp [score,tri,signEdge,edge,ij,jk,ik,ij.not_gt]
  split_ifs <;> first | norm_num; done | omega

theorem score_zero (t : ℕ) (ht : N ≤ 2*t+2) (i j k : Fin N)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : score t i j k = 0 := by
  rcases lt_or_gt_of_ne ij with hi|hi
  · rcases lt_or_gt_of_ne jk with hj|hj
    · exact score_sorted _ ht _ _ _ hi hj
    rw [score_last]
    rcases lt_or_gt_of_ne ik with hk|hk
    · exact score_sorted _ ht _ _ _ hk hj
    rw [score_first]
    exact score_sorted _ ht _ _ _ hk hi
  rw [score_first]
  rcases lt_or_gt_of_ne ik with hk|hk
  · exact score_sorted _ ht _ _ _ hi hk
  rw [score_last]
  rcases lt_or_gt_of_ne jk with hj|hj
  · exact score_sorted _ ht _ _ _ hj hk
  rw [score_first]
  exact score_sorted _ ht _ _ _ hj hi

end
end ProductVolume.Round
