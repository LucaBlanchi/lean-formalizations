module

public import Proofs.BiasTurning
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

open scoped Classical

theorem partner_self : i = partner d b i ↔ b=false ∧ project i=project d := by
  by_cases he : project i=project d
  · rw [partner_axis he]
    cases b <;> simp [he,half_ne]
  rw [partner_off he,eq_sub_iff_add_eq,axis]
  simp [he]

theorem reflect_fiber (d : Cycle r) (b : Bool) (i : Cycle r) :
    (univ.filter fun k => reflectWord d b k = reflectWord d b i) = {i,partner d b i} := by
  ext k
  simp only [mem_filter,mem_univ,true_and]
  rw [eq_comm,reflect_eq,mem_insert,mem_singleton]

theorem reflect_thin (d : Cycle r) (b : Bool) : thin (reflectWord d b) := by
  intro x
  obtain ⟨i,rfl⟩ := reflect_surj d b x
  rw [degree,reflect_fiber]
  exact card_le_two

theorem reflect_single (d : Cycle r) (b : Bool) (i : Cycle r) :
    reflectWord d b i ∈ singletons (reflectWord d b) ↔ b=false ∧ project i = project d := by
  rw [single_iff,degree,reflect_fiber,←partner_self]
  by_cases he : i=partner d b i
  · rw [←he];simp
  simp [he]

theorem reflect_card (d : Cycle r) :
    (singletons (reflectWord d true)).card = 0 := by
  rw [card_eq_zero]
  ext x
  obtain ⟨i,rfl⟩ := reflect_surj d true x
  simp [reflect_single]

theorem path_card (d : Cycle r) :
    (singletons (reflectWord d false)).card = 2 := by
  have he : singletons (reflectWord d false) =
      {reflectWord d false d,reflectWord d false (d+half r)} := by
    ext x
    obtain ⟨i,rfl⟩ := reflect_surj d false x
    rw [reflect_single,mem_insert,mem_singleton,eq_self,true_and,project_eq]
    constructor
    · rintro (rfl|rfl) <;> simp
    rw [eq_comm,reflect_eq,partner_axis rfl,
      eq_comm (a:=reflectWord d false i) (b:=reflectWord d false (d+half r)),reflect_eq,partner_axis (project_shift _)]
    simp
  have hh : reflectWord d false d ≠ reflectWord d false (d+half r) := by
    rw [Ne,reflect_eq,partner_axis rfl]
    simp [half_ne]
  rw [he];simp [hh]


end Bias

end ManovaMoments
