module
public import Proofs.Clopen
public import Mathlib.GroupTheory.OrderOfElement
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset

open Area
variable {r s : Bits}

def exponent (r s : Bits) (N : ℕ) := u s N - u r N

def kernel (r : Bits) : Subgroup P where
  carrier := {z | z ∈ D₂ ∧ ∀ n, readZ r n z = 0}
  one_mem' := ⟨D₂.one_mem,fun n => by unfold readZ;rw [map_one];rfl⟩
  mul_mem' := by
    rintro v w ⟨hv,h⟩ ⟨hw,k⟩
    exact ⟨D₂.mul_mem hv hw,fun n => by rw [read_mul r n hv,h,k,add_zero]⟩
  inv_mem' := by
    rintro v ⟨hv,h⟩
    exact ⟨D₂.inv_mem hv,fun n => by rw [read_inv r n hv,h,neg_zero]⟩

instance (r : Bits) : (kernel r).Normal where
  conj_mem := by
    rintro w ⟨hw,h⟩ z
    exact ⟨(derivedSeries_normal P 2).conj_mem _ hw _,fun n => (read_cj r n hw z).trans (h n)⟩

abbrev Model (r : Bits) := P ⧸ kernel r
def q (r : Bits) := QuotientGroup.mk' (kernel r)
theorem onto (r : Bits) : Function.Surjective (q r) := QuotientGroup.mk'_surjective _

theorem qkill {w : P} : q r w = 1 ↔ w ∈ D₂ ∧ ∀ n, readZ r n w = 0 := QuotientGroup.eq_one_iff _

theorem centre (r : Bits) : derivedSeries (Model r) 2 ≤ Subgroup.center (Model r) := by
  rw [← map_derivedSeries_eq (onto r)]
  rintro _ ⟨w,hw,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨z,rfl⟩ := onto r x
  rw [←commutatorElement_eq_one_iff_mul_comm,←map_commutatorElement,qkill]
  have hc : cj z w ∈ D₂ := (derivedSeries_normal P 2).conj_mem _ hw _
  refine ⟨D₂.mul_mem hc (D₂.inv_mem hw),fun n => ?_⟩
  change readZ r n (cj z w * w⁻¹) = 0
  rw [read_mul r n hc,read_cj r n hw,read_inv r n hw,add_neg_cancel]

theorem three (r : Bits) : derivedSeries (Model r) 3 = ⊥ := by
  apply eq_bot_iff.mpr
  apply Subgroup.commutator_le.mpr
  intro x hx y _
  rw [Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm]
  exact ((Subgroup.mem_center_iff.mp (centre r hx)) y).symm

theorem two_marks (r : Bits) :
    Subgroup.closure ({q r X,q r Y} : Set (Model r)) = ⊤ := by
  apply top_unique
  intro g hg; clear hg
  obtain ⟨w,rfl⟩ := onto r g
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Subgroup.one_mem _
  | of b => apply Subgroup.subset_closure; cases b <;> simp [X,Y]
  | inv_of b h => rw [map_inv]; exact Subgroup.inv_mem _ h
  | mul v w h k => rw [map_mul]; exact Subgroup.mul_mem _ h k

end FiniteResidual
