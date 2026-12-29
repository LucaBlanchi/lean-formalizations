module

public import Proofs.Local
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
open Finset Equiv
namespace ProductVolume.Round
noncomputable section
variable {N : ℕ}

/-- An oriented edge with the natural ordering. -/
def edge (i j : Fin N) : ℝ := if i < j then 1 else if j < i then -1 else 0

def tri (i j k : Fin N) : ℝ := edge j k - edge i k + edge i j

theorem edge_skew (i j : Fin N) : edge i j = -edge j i := by
  unfold edge; split_ifs <;> first | norm_num; done | omega

theorem tri_flip (x y z : Fin N) :
    tri x y z = -tri y x z ∧ tri x y z = -tri z y x ∧ tri x y z = -tri x z y := by
  unfold tri
  have a := edge_skew x y
  have b := edge_skew x z
  have c := edge_skew y z
  constructor
  · linarith
  constructor <;> linarith

theorem tri_abs (i j k : Fin N) : |tri i j k| ≤ 1 := by
  unfold tri edge
  split_ifs <;> first | norm_num; done | omega

def signEdge (t : ℕ) (i j : Fin N) : ℝ :=
  if i < j then (if j.val ≤ i.val+t then 1 else -1)
  else if j < i then (if i.val ≤ j.val+t then -1 else 1)
  else 0

theorem se_skew (t : ℕ) (i j : Fin N) : signEdge t i j = -signEdge t j i := by
  unfold signEdge
  split_ifs <;> first | norm_num; done | omega

theorem se_unit (t : ℕ) (i j : Fin N) (hne : i ≠ j) :
    signEdge t i j = 1 ∨ signEdge t i j = -1 := by
  unfold signEdge
  split_ifs <;> simp; omega

def row (t : ℕ) (i : Fin N) := ∑ j : Fin N, signEdge t i j

theorem near_after (t : ℕ) (i : Fin N) :
    #{j : Fin N | i < j ∧ j.val ≤ i.val + t} = min (N-1-i.val) t := by
  let k : Fin N := ⟨min (N-1) (i.val+t), by omega⟩
  have h : ({j : Fin N | i < j ∧ j.val ≤ i.val+t} : Finset _) = Ioc i k := by
    ext j; simp only [k,mem_filter,mem_univ,mem_Ioc,true_and,Fin.le_def]; omega
  rw [h,Fin.card_Ioc]
  simp [k]; omega

theorem near_before (t : ℕ) (i : Fin N) :
    #{j : Fin N | j < i ∧ i.val ≤ j.val + t} = min i.val t := by
  let k : Fin N := ⟨i.val-t,by omega⟩
  have h : ({j : Fin N | j < i ∧ i.val ≤ j.val + t} : Finset _) = Ico k i := by
    ext j; simp only [k,mem_filter,mem_univ,true_and,mem_Ico,Fin.le_def]; omega
  rw [h,Fin.card_Ico]
  simp [k]; omega

theorem row_formula (t : ℕ) (i : Fin N) :
    row t i = 2 * ↑(min (N-1-i.val) t) - 2 * ↑(min i.val t) -
      ↑(N-1-i.val) + (i.val : ℝ) := by
  have h (j : Fin N) : signEdge t i j =
      2 * (if i < j ∧ j.val ≤ i.val+t then (1:ℝ) else 0) -
      2 * (if j < i ∧ i.val ≤ j.val+t then (1:ℝ) else 0) -
      (if i < j then (1:ℝ) else 0) + (if j < i then (1:ℝ) else 0) := by
    unfold signEdge
    split_ifs <;> first | norm_num; done | omega
  have u : ({j : Fin N | i < j} : Finset _) = Ioi i := by ext; simp
  have v : ({j : Fin N | j < i} : Finset _) = Iio i := by ext; simp
  unfold row
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,Finset.sum_boole,near_after,
    near_before,u,v,Fin.card_Ioi,Fin.card_Iio]

end
end ProductVolume.Round
