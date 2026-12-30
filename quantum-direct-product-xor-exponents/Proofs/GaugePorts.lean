module

public import Proofs.GaugeScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Three real ports store the central, odd and second-difference parts
of the perturbed trajectory. This avoids passing to complex queries. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers Filter Topology
open scoped Classical
variable {X A Y : Type} [Fintype X] [TopologicalSpace Y]
    {enc : X → Cube A} {F : Vec X} {D : ℝ}

abbrev Port := Fin 3
abbrev Triple (X : Type) := Port → Vec X

def mix (a : ℝ) (u : Triple X) (j : Port) : Vec X :=
  if j=0 then 0 else if j=1 then u 0+a^2 • u 2 else u 1
def adj (a : ℝ) (u : Triple X) (j : Port) : Vec X :=
  if j=0 then u 1 else if j=1 then u 2 else a^2 • u 1

omit [Fintype X] in
@[fun_prop] theorem continuous_mix {a : Y → ℝ} {u : Y → Triple X} (j : Port)
    (ha : Continuous a) (hu : Continuous u) :
    Continuous (fun t => mix (a t) (u t) j) := by
  by_cases h : j=0
  · simp [mix,h];fun_prop
  by_cases h' : j=1 <;>simp [mix,h,h'] <;>fun_prop

omit [Fintype X] in
@[fun_prop] theorem continuous_adj {a : Y → ℝ} {u : Y → Triple X} (j : Port)
    (ha : Continuous a) (hu : Continuous u) :
    Continuous (fun t => adj (a t) (u t) j) := by
  by_cases h : j=0
  · simp [adj,h];fun_prop
  by_cases h' : j=1 <;>simp [adj,h,h'] <;>fun_prop

omit [Fintype X] in
theorem mix_scale (a c : ℝ) (u : Triple X) (j : Port) :
    mix a (c • u) j = c • mix a u j := by
  by_cases h : j=0
  · simp [mix,h]
  by_cases h' : j=1 <;>simp [mix,h,h',smul_add,smul_comm (a^2) c]

theorem three (f : Port → ℝ) : ∑ j,f j = f 0+f 1+f 2 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  rw [add_assoc];rfl

theorem compact_triple (X : Type) [Fintype X] :
    IsCompact {u : Triple X | (∑ j,norm2 (u j))=1} := by
  have he : {u : Triple X | (∑ j,norm2 (u j))=1} =
      Function.curry '' {v : Vec (Port × X) | norm2 v = 1} := by
    ext u
    constructor
    · intro hu
      refine ⟨Function.uncurry u,?_,rfl⟩
      change norm2 _ = _
      rw [norm2,dot,Fintype.sum_prod_type];exact hu
    rintro ⟨v,hv,rfl⟩
    change norm2 v = 1 at hv
    rw [norm2,dot,Fintype.sum_prod_type] at hv;exact hv
  rw [he];exact (compact_unit _).image (by unfold Function.curry;fun_prop)

namespace Witness
variable (W : Witness enc F D) (i : A) (a C s : ℝ)

def adjust (u : Triple X) (j : Port) :=
  W.half i (u j)+(dot 1 (adj a u j)-dot 1 (mix a u j)) • (1:Vec X)

@[fun_prop] theorem continuous_adjust {a : Y → ℝ} {u : Y → Triple X} (j : Port)
    (ha : Continuous a) (hu : Continuous u) :
    Continuous (fun t => W.adjust i (a t) (u t) j) := by
  unfold adjust half
  fun_prop

theorem balance (u : Triple X) :
    ∑ j,(dot (W.R i (u j)) (W.tilt i (u j)) - 2*dot (W.M i (mix a u j)) (u j) -
      2*dot (W.R i (u j)) (W.adjust i a u j)) = 0 := by
  rw [three]
  norm_num [adjust,half,mix,adj,W.cross,add_right,scale_right,addition,dot_scale]
  ring

def portsGap (u : Triple X) := ∑ j,W.gap i 0 C s (u j) (mix a u j)
def portsLead (u : Triple X) := ∑ j,W.lead i s (u j) (W.adjust i a u j)
def portsRest (u : Triple X) := ∑ j,W.rest i 0 C s (u j) (mix a u j) (W.adjust i a u j)

theorem port_identity (u : Triple X) :
    W.portsGap i a C s u = s*(W.portsLead i a s u + s^2*W.portsRest i a C s u) := by
  have h (j : Port) := W.complete i 0 C s (u j) (mix a u j) (W.adjust i a u j)
  unfold portsGap portsLead portsRest lead
  simp only [h,sum_add_distrib,←mul_sum,W.balance]
  ring

theorem port_zero (u : Triple X) :
    W.portsRest i a C 0 u = W.portsRest i a 0 0 u + C*∑ j,norm2 (u j) := by
  unfold portsRest
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [W.rest_zero i 0 C,W.rest_zero i 0 0 _ (mix a u j)]
  ring

end Witness
end DirectProduct.Bend
