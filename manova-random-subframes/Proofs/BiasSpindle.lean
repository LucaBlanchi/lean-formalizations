module

public import Proofs.BiasLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}
open scoped Fin.CommRing
variable {r : ℕ} [NeZero r] {V : Type} [DecidableEq V] {f : Cycle r → V}

variable {i d k : Cycle r} {b : Bool}

theorem axis (i d : Cycle r) : i+i=d+d ↔ project i=project d := by
  rw [project_eq]
  constructor
  · intro h
    have hg : (i-d)+(i-d)=0 := by rw [sub_add_sub_comm,h,sub_self]
    rcases double_zero _ hg with he|he
    · exact Or.inl (sub_eq_zero.mp he)
    exact Or.inr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))
  rintro (rfl|rfl)
  · rfl
  rw [add_add_add_comm,half_pair,add_zero]

def partner (d : Cycle r) (b : Bool) (i : Cycle r) :=
  if b ∧ project i = project d then i+half r else d+d-i

theorem partner_axis (hd : project i=project d) : partner d b i =
    if b then i+half r else i := by
  rw [partner,←(axis i d).mpr hd,add_sub_cancel_right]
  simp [hd]

theorem partner_off (hd : project i ≠ project d) : partner d b i = d+d-i := by
  simp [partner,hd]

theorem partner_twice (d : Cycle r) (b : Bool) : Involutive (partner d b) := by
  intro i
  by_cases hi : project i=project d
  · rw [partner_axis hi]
    cases b
    · simp [partner,←(axis i d).mpr hi]
    rw [ite_eq_left rfl,partner_axis ((project_shift i).trans hi),ite_eq_left rfl,add_assoc,
      half_pair,add_zero]
  have hj : project (d+d-i) ≠ project d := by
    intro h
    apply hi
    rw [←axis]
    have hu := (axis _ _).mpr h
    rw [sub_add_sub_comm] at hu
    exact (add_left_cancel (sub_eq_iff_eq_add.mp hu)).symm
  rw [partner_off hi,partner_off hj,sub_sub_cancel]

@[instance_reducible] def relation (d : Cycle r) (b : Bool) : Setoid (Cycle r) where
  r i k := k=i ∨ k=partner d b i
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro i k (rfl|rfl)
      · exact Or.inl rfl
      exact Or.inr (partner_twice d b i).symm
    rintro i k l (rfl|rfl) h
    · exact h
    rcases h with rfl|rfl
    · exact Or.inr rfl
    exact Or.inl (partner_twice d b i)

abbrev reflectWord (d : Cycle r) (b : Bool) := Quotient.mk (relation d b)
theorem reflect_eq (i k : Cycle r) :
    reflectWord d b i=reflectWord d b k ↔ k=i ∨ k=partner d b i := Quotient.eq

theorem reflect_flip (d : Cycle r) (b : Bool) (i : Cycle r) :
    reflectWord d b i = reflectWord d b (d+d-i) := by
  rw [reflect_eq]
  by_cases hi : project i=project d
  · exact Or.inl (by rw [←(axis i d).mpr hi,add_sub_cancel_right])
  exact Or.inr (partner_off hi).symm

theorem reflect_surj (d : Cycle r) (b : Bool) : Surjective (reflectWord d b) :=
  Quotient.mk_surjective

theorem reflect_ker (d : Cycle r) (b : Bool) : Setoid.ker (reflectWord d b) = relation d b :=
  Setoid.ker_mk_eq _


end Bias

end ManovaMoments
