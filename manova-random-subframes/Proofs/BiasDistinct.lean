module

public import Proofs.BiasClassify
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

theorem compare_axes {c : Bool} (hc : c → 2<r) (he : relation i b=relation k c) :
    project i=project k ∧ b=c := by
  have hh : Setoid.ker (reflectWord i b) = Setoid.ker (reflectWord k c) := by
    rw [reflect_ker,reflect_ker,he]
  have ha := turns_axis hc ((ker_iff hh _ _).mp (turns_center i b))
  have hg (d : Cycle r) (z : Bool) (hd : project i=project d) :
      reflectWord d z i = reflectWord d z (i+half r) ↔ z = true := by
    rw [reflect_eq,partner_axis hd]
    cases z <;> simp [half_ne]
  have ht := ker_iff hh i (i+half r)
  rw [hg _ _ rfl,hg _ _ ha] at ht
  exact ⟨ha,by cases b <;> cases c <;> simp_all⟩

theorem axes_inj (hb : b → 2<r) : Injective (fun i : Fin r => relation (firstHalf i) b) := by
  intro i k he
  simpa only [project_first] using (compare_axes hb he).1

theorem axis_disjoint (i k : Cycle r) : relation i true ≠ relation k false := by
  intro he
  exact Bool.noConfusion (compare_axes (by simp) he).2

theorem path_not_loop (i : Cycle r) : relation i false ≠ periodic r := by
  intro he
  have hh : Setoid.ker (reflectWord i false) = Setoid.ker (@project r) := by
    rw [reflect_ker];exact he
  have hg := (ker_iff hh i (i+half r)).mpr (project_shift _).symm
  simp [reflect_eq,partner_axis rfl,half_ne] at hg

theorem cycle_not_loop (i : Cycle r) (hr : 2<r) : relation i true ≠ periodic r := by
  intro he
  have hh : Setoid.ker (reflectWord i true) = Setoid.ker (@project r) := by
    rw [reflect_ker];exact he
  have hg := (ker_iff hh _ _).mp (turns_center i true)
  rcases (project_eq _ _).mp hg with hu|hu
  · have hs : (1:Cycle r)+1=0 := by
      apply add_left_cancel (a:=i-1)
      rw [←add_assoc,sub_add_cancel,add_zero,hu]
    have hv := congrArg Fin.val hs
    rw [val_two (by omega),Fin.val_zero] at hv
    contradiction
  have hs : (1:Cycle r)+1=half r := by
    have hh : i+1+half r=i-1 := hu.symm
    have hv : i+1=i-1+half r := by rw [←hh,add_assoc,half_pair,add_zero]
    apply add_left_cancel (a:=i-1)
    rw [←add_assoc,sub_add_cancel]
    exact hv
  have hv := congrArg Fin.val hs
  rw [val_two (by omega)] at hv
  exact hr.ne hv


end Bias

end ManovaMoments
