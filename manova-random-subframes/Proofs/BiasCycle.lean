module

public import Proofs.BiasNeighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
open scoped Fin.CommRing
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

abbrev Cycle (r : ℕ) := Fin (2*r)

variable {r : ℕ} [NeZero r]

theorem r_pos (r : ℕ) [NeZero r] : 0 < r := Nat.pos_of_ne_zero (NeZero.ne _)

def half (r : ℕ) [NeZero r] : Cycle r := ⟨r,by have := r_pos r;omega⟩
def firstHalf (i : Fin r) : Cycle r := ⟨i.val,by omega⟩
def secondHalf (i : Fin r) : Cycle r := ⟨r+i.val,by omega⟩
def project (i : Cycle r) : Fin r := ⟨if i.val<r then i.val else i.val-r,by split <;> omega⟩

theorem half_ne (r : ℕ) [NeZero r] : half r ≠ 0 :=
  fun h => (NeZero.ne r) (congrArg Fin.val h)

theorem half_cast (r : ℕ) [NeZero r] : (r:Cycle r) = half r := by
  ext
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (by have := r_pos r;omega)]
  rfl

theorem half_pair (r : ℕ) [NeZero r] : half r + half r = 0 := by
  ext
  rw [Fin.val_add,Fin.val_zero]
  change (r+r)%(2*r)=0
  rw [←two_mul,Nat.mod_self]

theorem double_zero (i : Cycle r) (he : i+i=0) : i=0 ∨ i=half r := by
  have hh := congrArg Fin.val he
  rw [Fin.val_add,Fin.val_zero] at hh
  by_cases hg : i.val+i.val<2*r
  · rw [Nat.mod_eq_of_lt hg] at hh
    left;ext;change i.val=0;omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hg),Nat.mod_eq_of_lt (by omega)] at hh
  right;ext;change i.val=r;omega

theorem neg_half (r : ℕ) [NeZero r] : -half r = half r :=
  neg_eq_of_add_eq_zero_right (half_pair _)

omit [NeZero r] in
theorem project_first (i : Fin r) : project (firstHalf i) = i := by
  ext; simp [project,firstHalf]

omit [NeZero r] in
theorem project_second (i : Fin r) : project (secondHalf i) = i := by
  ext;simp [project,secondHalf]

omit [NeZero r] in
theorem split_cycle (i : Cycle r) : i=firstHalf (project i) ∨ i=secondHalf (project i) := by
  by_cases h : i.val < r
  · left;ext;simp [firstHalf,project,h]
  right;ext;simp [secondHalf,project,h];omega

theorem first_shift (i : Fin r) : firstHalf i + half r = secondHalf i := by
  ext
  rw [Fin.val_add,Nat.mod_eq_of_lt (by change i.val+r < 2*r;omega)]
  change i.val+r=r+i.val
  omega

theorem project_shift (i : Cycle r) : project (i+half r) = project i := by
  rcases split_cycle i with h|h
  · conv => lhs;rw [h,first_shift,project_second]
  conv => lhs;rw [h,←first_shift,add_assoc,half_pair,add_zero,project_first]

theorem project_eq (i k : Cycle r) :
    project i = project k ↔ i=k ∨ i=k+half r := by
  constructor
  · intro h
    rcases split_cycle i with hi|hi <;> rcases split_cycle k with hk|hk <;>
      rw [h] at hi
    · exact Or.inl (hi.trans hk.symm)
    · right;conv => rhs;rw [hk,←first_shift,add_assoc,half_pair,add_zero]
      exact hi
    · right;conv => rhs;rw [hk,first_shift]
      exact hi
    exact Or.inl (hi.trans hk.symm)
  rintro (rfl|rfl)
  · rfl
  exact project_shift _

theorem half_split (i : Cycle r) : ∃ k : Cycle r, i=k+k ∨ i=k+k+1 := by
  let k := i.val/2
  have hc : i.val=k+k ∨ i.val=k+k+1 := by unfold k;omega
  refine ⟨k,?_⟩
  have he : (i.val:Cycle r)=i := by simp
  rcases hc with h|h
  · left;rw [←he,h,Nat.cast_add]
  right;rw [←he,h,Nat.cast_add,Nat.cast_add,Nat.cast_one]


end Bias

end ManovaMoments
