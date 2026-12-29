module
public import Proofs.Metabelian
public import Mathlib.Order.Filter.AtTopBot.Basic
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset
open Area Filter

def project (n : ℕ) (v : Plane) : Grid n := (v.1,v.2)

theorem eventually_int (x y : ℤ) :
    ∀ᶠ n in atTop, ((x : ZMod (period n)) = y ↔ x = y) := by
  filter_upwards [eventually_ge_atTop (x-y).natAbs] with n hn
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,period_eq]
  have h : (n:ℤ)+3 < m (n+1) := by
    have hu : n+3 < 2^(n+1+2) := Nat.lt_two_pow_self
    have hv := Nat.self_le_factorial (2^(n+1+2))
    unfold m; exact_mod_cast hu.trans_le hv
  constructor
  · intro hd
    exact (sub_eq_zero.mp (small_eq hd (by omega) (by omega))).symm
  rintro rfl; simp

theorem eventually_grid (v t : Plane) :
    ∀ᶠ n in atTop, (project n v = project n t ↔ v = t) := by
  filter_upwards [eventually_int v.1 t.1,eventually_int v.2 t.2] with n h k
  simp [project,h,k,Prod.ext_iff]

def readA (w : P) (n : ℕ) (v : Plane) := (eval (0 : Grid n) w).A (project n v)

theorem atomic (z : P) (v : Plane) :
    ∀ᶠ n in atTop, readA (cj z a) n v =
      (Finsupp.single (index z) (1:ℤ)) v - (Finsupp.single (index z) (1:ℤ)) (v-(0,1)) := by
  filter_upwards [eventually_grid (index z) v,eventually_grid (index z) (v-(0,1))] with n h k
  have e : project n (v-(0,1)) = project n v - (0,1) := by simp [project]
  have ha := (basic (0:Grid n) 0).1
  unfold readA cj
  rw [map_mul,map_mul,map_inv,(conjugate (h:=eval (0:Grid n) z) ha _).1,(basic _ _).2.1,coords,
    pulse_shift,zero_add]
  rw [e] at k
  change pulse (project n (index z)) (project n v) = _
  simp only [pulse,signal,Finsupp.single_apply,(eq_comm.trans h),(eq_comm.trans k)]

theorem readA_mul {w : P} (hw : w ∈ D₁) (z : P) (n : ℕ) (v : Plane) :
    readA (w*z) n v = readA w n v + readA z n v := by
  unfold readA;rw [map_mul,row,first _ _ hw,sub_zero]

theorem read_neg {w : P} (hw : w ∈ D₁) (n : ℕ) (v : Plane) :
    readA w⁻¹ n v = -readA w n v := by
  unfold readA;rw [map_inv,row_inv,first _ _ hw,add_zero]

theorem ledger {w : P} (hw : w ∈ D₁) :
    ∃ c : Record, output c = dmap w ∧ ∀ v, ∀ᶠ n in atTop,
      readA w n v = c v - c (v-(0,1)) := by
  rw [gen_one] at hw
  induction hw using Subgroup.closure_induction with
  | one => exact ⟨0,by rw [output_zero,map_one],fun v => Eventually.of_forall fun n => by
      unfold readA;rw [map_one];simp;rfl⟩
  | mem _ h =>
    obtain ⟨z,x,hx,rfl⟩ := h
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨_,output_atom z,atomic z⟩
  | mul w z hw _ h k =>
    change w ∈ generated {a} at hw
    rw [←gen_one] at hw
    obtain ⟨c,hc,u⟩ := h
    obtain ⟨d,hd,j⟩ := k
    refine ⟨c+d,by rw [output_add,hc,hd,map_mul],fun v => ?_⟩
    filter_upwards [u v,j v] with n i l
    rw [readA_mul hw,i,l,Finsupp.add_apply,Finsupp.add_apply];ring
  | inv w hw h =>
    change w ∈ generated {a} at hw
    rw [←gen_one] at hw
    obtain ⟨c,hc,u⟩ := h
    refine ⟨-c,by rw [output_neg,hc,map_inv],fun v => ?_⟩
    filter_upwards [u v] with n i
    rw [read_neg hw,i,Finsupp.neg_apply,Finsupp.neg_apply];ring

end FiniteResidual
