module
public import Proofs.Shift.Second

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def reads (w : P) (c : Record) : Prop :=
  w ∈ D₂ ∧ ∀ v, ∀ᶠ n in atTop, (Area.eval (project n v) w).C = lap c v

variable {x y : P} {c d : Record}
lemma reads.unique (h : reads x c) (k : reads x d) : c = d := by
  apply sub_eq_zero.mp
  apply rigid
  intro v
  obtain ⟨_,ha,hb⟩ := ((h.2 v).and (k.2 v)).exists
  have he := ha.symm.trans hb
  simp only [lap,Finsupp.sub_apply] at he ⊢
  omega

lemma reads.mul (h : reads x c) (k : reads y d) : reads (x*y) (c+d) := by
  refine ⟨D₂.mul_mem h.1 k.1,fun v => ?_⟩
  filter_upwards [h.2 v,k.2 v] with n a b
  rw [map_mul,center,a,b,second _ x h.1]
  simp [axis,cross,lap]; ring

lemma reads.inv (h : reads x c) : reads x⁻¹ (-c) := by
  refine ⟨D₂.inv_mem h.1,fun v => ?_⟩
  filter_upwards [h.2 v] with n a
  rw [map_inv,second _ x h.1,←axis_neg,axis_val,a]
  simp [lap];ring

lemma reads.conj (h : reads x c) (z : P) : reads (cj z x) c := by
  refine ⟨(derivedSeries_normal P 2).conj_mem _ h.1 z,fun v => ?_⟩
  filter_upwards [h.2 v] with n a
  rw [cj,map_mul,map_mul,map_inv,second _ x h.1,← (central _ _).eq,mul_inv_cancel_right,axis_val,a]

abbrev atom (v : Plane) := Finsupp.single v (1 : ℤ)
def diff (v : Plane) := atom (-v) - atom v
lemma read_test (x : P) : reads (test x) (diff (index x)) := by
  refine ⟨test_mem _,fun v => ?_⟩
  filter_upwards [peak v (-(index x)),peak v (index x)] with n a b
  rw [show project n (-index x) = -bar n x by simp [project,index,bar],sub_neg_eq_add] at a
  change shape (project n v - bar n x) = _ at b
  rw [response',a,b]
  simp only [lap,diff,Finsupp.sub_apply,atom]
  ring

lemma read_exists (h : x ∈ D₂) : ∃ c, reads x c := by
  rw [gen_two] at h
  induction h using Subgroup.closure_induction with
  | one => exact ⟨0,D₂.one_mem,fun v => Eventually.of_forall fun n => by
      rw [map_one];change 0 = _;simp [lap]⟩
  | mem w hw =>
    obtain ⟨z,_,⟨t,rfl⟩,rfl⟩ := hw
    exact ⟨_,(read_test t).conj z⟩
  | mul _ _ _ _ hx hy => exact ⟨_,hx.choose_spec.mul hy.choose_spec⟩
  | inv _ _ hx => exact ⟨_,hx.choose_spec.inv⟩

open Classical in
def skew (x : P) : Record := if h : x ∈ D₂ then (read_exists h).choose else 0
lemma reading (h : x ∈ D₂) : reads x (skew x) := by
  rw [skew,dite_eq_left h]
  exact (read_exists h).choose_spec
lemma reads.eq (h : reads x c) : skew x = c := (reading h.1).unique h
lemma skew_test (x : P) : skew (test x) = diff (index x) := (read_test x).eq

end FiniteResidual.Shift
