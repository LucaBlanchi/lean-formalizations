module

public import Proofs.BiasDistinct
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

def share (s : Pattern (2*r)) (u : Scenario a) :=
  (if s=periodic r then (u.x:ℂ)^r * loopTerm u.Q r else 0) +
  (∑ i : Fin r, if s=relation (firstHalf i) false then -(fixedTerm u.m:ℂ)*(u.x:ℂ)^r else 0) +
  ∑ i : Fin r, if 2<r ∧ s=relation (firstHalf i) true then (u.x:ℂ)^r else 0

theorem share_periodic (u : Scenario a) (r : ℕ) [NeZero r] :
    share (periodic r) u = (u.x:ℂ)^r * loopTerm u.Q r := by
  have hh (i : Fin r) : periodic r ≠ relation (firstHalf i) false :=
    Ne.symm (path_not_loop _)
  have he (i : Fin r) : ¬ (2<r ∧ periodic r=relation (firstHalf i) true) :=
    fun h => cycle_not_loop _ h.1 h.2.symm
  simp [share,hh,he]

theorem share_path (u : Scenario a) (d : Fin r) :
    share (relation (firstHalf d) false) u = -(fixedTerm u.m:ℂ)*(u.x:ℂ)^r := by
  have hh (i : Fin r) : relation (firstHalf d) false ≠ relation (firstHalf i) true :=
    Ne.symm (axis_disjoint _ _)
  have he (i : Fin r) : relation (firstHalf d) false = relation (firstHalf i) false ↔ d=i :=
    (axes_inj (r:=r) (b:=false) (by simp)).eq_iff
  simp [share,hh,he,path_not_loop]

theorem share_cycle (u : Scenario a) (d : Fin r) (hr : 2<r) :
    share (relation (firstHalf d) true) u = (u.x:ℂ)^r := by
  have he (i : Fin r) : relation (firstHalf d) true = relation (firstHalf i) true ↔ d=i :=
    (axes_inj (r:=r) (b:=true) (fun _ => hr)).eq_iff
  simp [share,hr,axis_disjoint,he,cycle_not_loop _ hr]

theorem near_share (a : ℝ) (s : Pattern (2*r)) :
    Near (fun u : Scenario a => piece u s) (share s) := by
  by_cases hp : s=periodic r
  · subst s;simpa only [show share (a:=a) (periodic r) =
      fun u => (u.x:ℂ)^r * loopTerm u.Q r from funext fun _ => share_periodic _ _] using piece_loop a r
  by_cases hh : ∃ i : Fin r, s=relation (firstHalf i) false
  · obtain ⟨i,rfl⟩ := hh
    exact (path_limit a (firstHalf i)).trans (Near.of_eq fun u => (share_path u i).symm)
  by_cases hc : 2<r ∧ ∃ i : Fin r, s=relation (firstHalf i) true
  · obtain ⟨hr,i,rfl⟩ := hc
    exact (cycle_limit a (firstHalf i) (by omega)).trans (Near.of_eq fun u => (share_cycle u i hr).symm)
  have he : ¬good (Quotient.mk s) := by
    intro hg
    have hu := classify hg
    rw [show Setoid.ker (Quotient.mk s) = s from Setoid.ker_mk_eq _] at hu
    exact hc ((hu.resolve_left hp).resolve_left hh)
  have hz := bad_piece a (f:=Quotient.mk s) Quotient.mk_surjective (Or.inl he)
  rw [show Setoid.ker (Quotient.mk s) = s from Setoid.ker_mk_eq _] at hz
  have h1 (i : Fin r) : s≠relation (firstHalf i) false := fun h => hh ⟨i,h⟩
  have h2 (i : Fin r) : ¬ (2<r ∧ s=relation (firstHalf i) true) := fun h => hc ⟨h.1,i,h.2⟩
  exact hz.trans (Near.of_eq fun _ => by simp [share,h1,h2,hp])

theorem sum_share (u : Scenario a) (r : ℕ) [NeZero r] :
    ∑ s : Pattern (2*r), share s u = predicted u.m u.Q u.x (2*r) := by
  rw [predicted,ite_eq_left (by omega),Nat.mul_div_cancel_left _ (by decide : 0<2)]
  unfold share
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=univ) (t:=(univ : Finset (Fin r))),
    sum_comm (s:=univ) (t:=(univ : Finset (Fin r)))]
  by_cases hr : 2<r
  · simp [hr,countTerm,show r≠1 by omega,show r≠2 by omega];ring
  have hp := r_pos r
  rcases (show r=1 ∨ r=2 by omega) with rfl|rfl <;> simp [countTerm] <;> ring


end Bias

end ManovaMoments
