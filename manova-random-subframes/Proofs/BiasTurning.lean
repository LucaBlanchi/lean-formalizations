module

public import Proofs.BiasSpindle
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

theorem val_one (r : ℕ) [NeZero r] : (1:Cycle r).val=1 := by
  change 1%(2*r)=1
  exact Nat.mod_eq_of_lt (by have := r_pos r;omega)

theorem val_two (hr : 1 < r) : ((1:Cycle r)+1).val=2 := by
  rw [Fin.val_add,val_one,Nat.mod_eq_of_lt (by omega)]

theorem no_midpoint (i : Cycle r) : i+i ≠ 1 := by
  intro h
  have he := congrArg Fin.val h
  rw [Fin.val_add,val_one] at he
  by_cases hu : i.val+i.val < 2*r
  · rw [Nat.mod_eq_of_lt hu] at he;omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hu),Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem step_ne (i : Cycle r) : i ≠ i+1 := by
  intro h
  have hh : (1:Cycle r) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  exact no_midpoint (0:Cycle r) (by rw [hh,add_zero])

theorem reflect_proper (d : Cycle r) (hb : b → 1 < r) : proper (reflectWord d b) := by
  intro i hi
  rw [reflect_eq,partner] at hi
  have hh := hi.resolve_left (Ne.symm (step_ne i))
  split at hh
  next h =>
    have he := congrArg Fin.val (add_left_cancel hh)
    rw [val_one] at he
    exact (hb h.1).ne he
  apply no_midpoint (d-i)
  rw [sub_add_sub_comm,←sub_sub,←hh,add_sub_cancel_left]

theorem turns_center (d : Cycle r) (b : Bool) : turns (reflectWord d b) d := by
  unfold turns
  exact (reflect_flip d b (d-1)).trans (by congr 1;abel)

theorem turns_axis (hb : b → 2 < r) (ht : turns (reflectWord d b) i) :
    project i=project d := by
  rw [turns,reflect_eq,partner] at ht
  have he (h : i+1=i-1) : (1:Cycle r)+1=0 := by
    have hh := congrArg (fun z => z+1) h
    change i+1+1=i-1+1 at hh
    rw [sub_add_cancel,add_assoc] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  rcases ht with h|h
  · by_cases hr : r=1
    · subst r;exact Subsingleton.elim ..
    have ht := congrArg Fin.val (he h)
    rw [val_two (by have := r_pos r;omega),Fin.val_zero] at ht
    contradiction
  split at h
  next hh =>
    have hr := hb hh.1
    have hk : (1:Cycle r)+1=half r := by
      apply add_left_cancel (a:=i-1)
      convert h using 1
      abel
    have hu := congrArg Fin.val hk
    rw [val_two (by omega)] at hu
    exact (hr.ne hu).elim
  rw [←axis]
  have hh := eq_sub_iff_add_eq.mp h
  exact (show i+i=i+1+(i-1) by abel).trans hh


end Bias

end ManovaMoments
