module
public import Proofs.InsertTower
@[expose] public section
noncomputable section
namespace RadicalPC.Substitution
open Finset MvPolynomial
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
variable {D w : ℕ}
local notation "Vec₁" => Vec (J × T) K
local notation "Seq₁" => ℕ → Vec (J × T) K
variable {M : Type} [DecidableEq M] [Fintype M]
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ
local notation "Y" => MvPolynomial M K

def read (D : ℕ) (Z : Y) (p : Seq₁) (I : Finset (J × T)) : Y :=
  ∑ k ∈ range (D+1), C (p k I) * Z^k

omit [Fintype M] [DecidableEq M] in
theorem read_top {p : Seq₁} (Z : Y) (hp : Good D w p) (ht : 0 < t)
    {I : Finset (J × T)} (hi : I.card < D) :
    read D Z p I = ∑ k ∈ range D, C (p k I) * Z^k := by
  have hh : D ≤ D*t := Nat.le_mul_of_pos_right D ht
  simp [read,sum_range_succ,hp.weight D I (by omega)]

omit [Fintype M] [DecidableEq M] in
theorem read_step {p : Seq₁} (Z : Y) (hp : Good D w p) (ht : 0 < t)
    {I : Finset (J × T)} (hi : I.card+t ≤ D) :
    ∑ j : J, read D Z p (I ∪ row T j) = read D Z p I * Z := by
  rw [read_top Z hp ht (show I.card < D by omega)]
  simp only [read]
  rw [sum_comm,sum_range_succ',sum_mul]
  have he (k : ℕ) : ∑ j : J, C (p k (I ∪ row T j)) * Z^k = C (step (p k) I) * Z^k := by
    rw [← sum_mul,step,map_sum]
  simp_rw [he]
  rw [hp.ann I hi,Pi.zero_apply,map_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro k _
  rw [hp.next k I hi,pow_succ,mul_assoc]

omit [Fintype M] [DecidableEq M] in
theorem read_empty {p : Seq₁} (Z : Y) (hp : Good D w p) (ht : 0 < t) :
    read D Z p ∅ = C (p 0 ∅) := by
  unfold read
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),pow_zero,mul_one]
  intro k _ hk
  have hh := Nat.mul_pos (Nat.pos_of_ne_zero hk) ht
  simp [hp.weight k ∅ (by simp;omega)]

omit [Fintype M] [DecidableEq M] in
theorem read_split {p a b : Seq₁} (Z : Y) (ht : 0 < t) (hb : Good D w b)
    {I : Finset (J × T)} {x : J × T} (hi : I.card < D)
    (h : p 0 (insert x I) = a 0 I ∧
        ∀ k, p (k+1) (insert x I) = a (k+1) I + b k I) :
    read D Z p (insert x I) = read D Z a I + read D Z b I * Z := by
  rw [read_top Z hb ht hi]
  unfold read
  rw [sum_range_succ',sum_range_succ' (fun k => C (a k I) * Z^k),h.1,sum_mul]
  simp_rw [h.2,map_add,add_mul,pow_succ,← mul_assoc]
  rw [sum_add_distrib]
  ring

omit [Fintype M] [DecidableEq M] in
theorem read_degree {p : Seq₁} {Z : Y} (hz : Z.totalDegree ≤ 1) (hp : Good D w p)
    (ht : 0 < t) (I : Finset (J × T)) (ne : read D Z p I ≠ 0) :
    w + (read D Z p I).totalDegree*t ≤ I.card := by
  have hw : w ≤ I.card := by
    by_contra! h
    apply ne
    exact sum_eq_zero fun k _ => by rw [hp.weight k _ (by omega),map_zero,zero_mul]
  rw [← Nat.le_sub_iff_add_le' hw,← Nat.le_div_iff_mul_le ht]
  apply totalDegree_finsetSum_le
  intro k _
  by_cases hk : w+k*t ≤ I.card
  · have hh : k ≤ (I.card-w)/t := (Nat.le_div_iff_mul_le ht).mpr (by omega)
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pow Z k).trans ((Nat.mul_le_mul_left k hz).trans (by simpa))
  simp [hp.weight k I (by omega)]

end RadicalPC.Substitution
