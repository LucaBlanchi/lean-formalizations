module

public import Proofs.Persistent.Tiles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scale the third and fourth coordinates together, keeping the
first two uniformly small. This makes the delay approach the shell. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {w k b s R M A i : ℕ} {u : Coord} {V P : Coord → ℕ}

def middle (A : ℕ) (u : Coord) : ℕ :=
  if u.2 = 0 then 3 else if u.2 = 1 then 7 else if u.2 = 2 then A else A+13

def model (A k : ℕ) := packed (middle A) (k+3)
def unitScale (w k : ℕ) := w * 4^(4*(k+3))

lemma model_pos (A k : ℕ) (u : Coord) : 0 < model A k u := by unfold model packed;positivity
lemma unitScale_le (w k : ℕ) : w ≤ unitScale w k := Nat.le_mul_of_pos_right _ (by positivity)

structure Window (P : Coord → ℕ) (A k b M : ℕ) : Prop where
  positive : 0 < M
  large : 100 ≤ A
  bounds : ∀ u ∈ tiles k b, (middle A u-1)*M ≤ P u ∧ P u ≤ (middle A u+2)*M

lemma Near.window (p : Near P (model A k) (tiles k b) w) (g : b ≤ 3) (a : 100 ≤ A) (l : 0 < w) :
    Window P A k b (unitScale w k) := by
  have t := unitScale_le w k
  refine ⟨by omega,a,fun u hu => ?_⟩
  have q := p _ (singleton_subset_iff.mpr hu)
  rw [total_single,total_single] at q
  have lt := index_lt (tiles_in _ g hu) (Subset.refl _)
  have f : w*4^index u ≤ unitScale w k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt.le)
  have e : w*model A k u = middle A u * unitScale w k + w*4^index u := by
    unfold model unitScale packed
    ring
  rw [e] at q
  have v : 1 ≤ middle A u := by unfold middle;split_ifs <;> omega
  rw [Nat.sub_mul,one_mul,add_mul]
  omega

namespace Window
variable (p : Window P A k b M)
include p

lemma position (hi : i < k) :
    2*M ≤ P (i,0) ∧ P (i,0) ≤ 5*M ∧
    6*M ≤ P (i,1) ∧ P (i,1) ≤ 9*M ∧
    A*M ≤ P (i,2)+M ∧ P (i,2) ≤ A*M+2*M ∧
    A*M+12*M ≤ P (i,3) ∧ P (i,3) ≤ A*M+15*M := by
  have t (j : Fin 4) := p.bounds (i,j) (mem_union_left _ (mem_axes.mpr (mem_range.mpr hi)))
  have a := t 0
  have b := t 1
  have c := t 2
  have d := t 3
  simp [middle,Nat.sub_mul,add_mul] at a b c d
  omega

lemma toPadded (sep : Spread P (tiles k b) (4*radius s)) (m : s+2 ≤ M)
    (n : 4*k+b ≤ s) : Padded P (range k) (extra k b) s (A+15) M := by
  have a := p.large
  refine ⟨padding_extra _ _,m,by rw [card_range,card_extra];exact n,?_,?_,sep⟩
  · intro u hu
    obtain ⟨l,r⟩ := p.bounds u hu
    have d : 1 ≤ middle A u-1 ∧ middle A u + 2 ≤ A+15 := by unfold middle;split_ifs <;> omega
    exact ⟨le_trans (Nat.le_mul_of_pos_left _ d.1) l,r.trans (Nat.mul_le_mul_right _ d.2)⟩
  intro i hi
  have := p.position (mem_range.mp hi)
  have := Nat.mul_le_mul_right M a
  unfold Cone
  omega

lemma bounds_top (g : b ≤ 3) (l : 1 ≤ k) :
    k*(A*M) ≤ top P (range k) (extra k b) ∧
    top P (range k) (extra k b) ≤ k*(A*M+35*M) ∧
    k*(2*(A*M)+10*M) ≤ ∑ i ∈ range k, (P (i,2)+P (i,3)) := by
  have f := p.positive
  have lo : k*(A*M) ≤ base P (range k) := by
    have h : ∑ _ ∈ range k, A*M ≤ base P (range k) := by
      refine sum_le_sum fun i hi => ?_
      have := p.position (mem_range.mp hi)
      unfold height;omega
    simpa using h
  have up : base P (range k) ≤ k*(A*M+20*M) := by
    have h : base P (range k) ≤ ∑ _ ∈ range k, (A*M+20*M) := by
      refine sum_le_sum fun i hi => ?_
      have := p.position (mem_range.mp hi)
      unfold height;omega
    simpa using h
  have ex : total P (extra k b) ≤ k*(15*M) := by
    have h : total P (extra k b) ≤ ∑ _ ∈ extra k b, 5*M := by
      refine sum_le_sum fun u hu => ?_
      have t := (p.bounds u (mem_union_right _ hu)).2
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      simpa [middle] using t
    rw [sum_const,card_extra,smul_eq_mul] at h
    exact h.trans ((Nat.mul_le_mul_right _ g).trans (by
      have := Nat.le_mul_of_pos_left (15*M) l;omega))
  unfold top
  refine ⟨by omega,le_trans (Nat.add_le_add up ex) (by apply le_of_eq;ring),?_⟩
  have h : ∑ _ ∈ range k, (2*(A*M)+10*M) ≤ ∑ i ∈ range k, (P (i,2)+P (i,3)) := by
    refine sum_le_sum fun i hi => ?_
    have := p.position (mem_range.mp hi)
    omega
  simpa using h

end Window
end ChainLengths.Gains
