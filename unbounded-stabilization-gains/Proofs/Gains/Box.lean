module

public import Proofs.Gains.Separate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit separated parameters in a fixed box. The scale M also
dominates the accumulated error in every occupied clock interval. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {I : Finset ℕ} {u : Coord} {s k i : ℕ}

def stride (s : ℕ) := 2^(20*(s+2))
def scale (s k : ℕ) := stride s * 4^(4*k)

lemma radius_le (s : ℕ) : radius s ≤ 101*2^(6*s) := by
  have := (Nat.lt_two_pow_self (n:=s)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 6*s by omega))
  unfold radius
  omega

lemma scale_le (s k : ℕ) : stride s ≤ scale s k :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma stride_large (s : ℕ) :
    4*radius s < stride s ∧ 4*margin s + s+10 ≤ stride s := by
  have h : s+1 ≤ 2^s := Nat.lt_two_pow_self
  have r : 1 ≤ 2^(6*s) := by exact Nat.one_le_pow _ _ (by decide)
  have f : 2^s ≤ 2^(s+6*s) := Nat.pow_le_pow_right (by decide) (by omega)
  have g : 2^(6*s) ≤ 2^(s+6*s) := Nat.pow_le_pow_right (by decide) (by omega)
  have u : margin s ≤ 24*101*2^(s+6*s) := by
    unfold margin
    rw [pow_add,show 24*101*(2^s*2^(6*s))=24*2^s*(101*2^(6*s)) by ring]
    exact Nat.mul_le_mul (by omega) (radius_le s)
  have v : 2^15*2^(s+6*s) ≤ stride s := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := radius_le s
  omega

def centers (u : Coord) : ℕ :=
  if u.2 = 0 then 1 else if u.2 = 1 then 2 else if u.2 = 2 then 5 else 9

def data (s k : ℕ) (u : Coord) := stride s * packed centers k u

lemma box (h : u.1 < k) (s : ℕ) :
    scale s k * centers u ≤ data s k u ∧ data s k u < scale s k * (centers u+1) := by
  have t := index_lt (u:=u) (mem_axes.mpr (mem_range.mpr h)) (Subset.refl (range k))
  have p := pow_lt_pow_right₀ (by decide : 1 < 4) t
  unfold scale data packed
  rw [mul_assoc,mul_assoc (stride s) _ (centers u+1),mul_add _ (centers u),mul_one]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left p _) (by unfold stride;positivity)

lemma box_position (h : i < k) (s : ℕ) :
    scale s k ≤ data s k (i,0) ∧ data s k (i,0) < 2*scale s k ∧
    2*scale s k ≤ data s k (i,1) ∧ data s k (i,1) < 3*scale s k ∧
    5*scale s k ≤ data s k (i,2) ∧ data s k (i,2) < 6*scale s k ∧
    9*scale s k ≤ data s k (i,3) ∧ data s k (i,3) < 10*scale s k := by
  have a := box (u:=(i,0)) h s
  have b := box (u:=(i,1)) h s
  have c := box (u:=(i,2)) h s
  have d := box (u:=(i,3)) h s
  simp [centers] at a b c d
  omega

lemma params (h : I ⊆ range k) (l : 4*I.card ≤ s) :
    Parameters (data s k) I s (scale s k) := by
  have u := (stride_large s).2.trans (scale_le s k)
  refine ⟨by omega,l,?_,?_,separated h (stride_large s).1 centers⟩
  · rintro ⟨i,j⟩ hi
    have b := box (u:=(i,j)) (mem_range.mp (h (mem_axes.mp hi))) s
    have d : 1 ≤ centers (i,j) ∧ centers (i,j)+1 ≤ 10 := by
      unfold centers;split_ifs <;> omega
    exact ⟨le_trans (Nat.le_mul_of_pos_right _ d.1) b.1,
      b.2.le.trans (by rw [mul_comm 10];exact Nat.mul_le_mul_left _ d.2)⟩
  intro i hi
  have := box_position (mem_range.mp (h hi)) s
  unfold Cone
  omega

lemma max_base (h : I ⊆ range k) (s : ℕ) : base (data s k) I ≤ I.card * (12*scale s k) := by
  rw [←smul_eq_mul,←sum_const,base]
  refine sum_le_sum fun i hi => ?_
  have := box_position (mem_range.mp (h hi)) s
  unfold height
  omega

lemma min_sum (s k : ℕ) :
    k*(14*scale s k) ≤ ∑ i ∈ range k, (data s k (i,2)+data s k (i,3)) := by
  have h : ∑ _ ∈ range k, 14*scale s k ≤ ∑ i ∈ range k, (data s k (i,2)+data s k (i,3)) := by
    refine sum_le_sum fun i hi => ?_
    have := box_position (mem_range.mp hi) s
    omega
  simpa using h

end ChainLengths.Gains
