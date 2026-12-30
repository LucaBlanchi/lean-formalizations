module

public import Proofs.OperatorCfc
public import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

def total (A : Matrix ι ι ℝ) := ∑ i, ∑ j, A i j

def Packet (f : ℝ → ℝ) (A B : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (t : J → ℝ) (U : J → Matrix ι ι ℝ),
    (∀ i, 0 ≤ t i) ∧ (∀ i, PosSemidef (U i)) ∧ ∑ i, U i = A ∧
    ∑ i, t i • U i = B ∧ ∑ i, f (t i)*total (U i) = c

omit [DecidableEq ι] in
theorem total_smul (t : ℝ) (A : Matrix ι ι ℝ) : total (t • A) = t*total A := by
  simp [total,Finset.mul_sum]

namespace Packet
variable {A' B' : Matrix ι ι ℝ} {c c' : ℝ}
omit [DecidableEq ι] in
theorem add (h : Packet f A B c) (h' : Packet f A' B' c') :
    Packet f (A+A') (B+B') (c+c') := by
  obtain ⟨I,_,t,U,ht,hu,rfl,rfl,rfl⟩ := h
  obtain ⟨J,_,s,V,hs,hv,rfl,rfl,rfl⟩ := h'
  refine ⟨I ⊕ J,inferInstance,Sum.elim t s,Sum.elim U V,?_,?_,?_,?_,?_⟩
  · exact Sum.rec ht hs
  · exact Sum.rec hu hv
  all_goals rw [Fintype.sum_sum_type]; rfl

omit [DecidableEq ι] in
theorem smul (h : Packet f A B c) (ha : 0 ≤ a) : Packet f (a • A) (a • B) (a*c) := by
  obtain ⟨I,_,t,U,ht,hu,rfl,rfl,rfl⟩ := h
  refine ⟨I,inferInstance,t,fun i => a • U i,ht,fun i => (hu i).smul ha,?_,?_,?_⟩
  · rw [smul_sum]
  · rw [smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [total_smul];ring

omit [DecidableEq ι] in
theorem atom (f : ℝ → ℝ) (ht : 0 ≤ t) (hA : PosSemidef A) :
    Packet f A (t • A) (f t*total A) := by
  exact ⟨Unit,inferInstance,fun _ => t,fun _ => A,fun _ => ht,fun _ => hA,
    by simp,by simp,by simp⟩

omit [DecidableEq ι] in
theorem zero : Packet f (0:Matrix ι ι ℝ) 0 0 := by
  simpa [total] using atom f (A:=(0:Matrix ι ι ℝ)) (le_refl 0) PosSemidef.zero

end Packet

end Operator

end ManovaMoments
