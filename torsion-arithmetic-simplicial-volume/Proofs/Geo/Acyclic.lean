module

public import Proofs.Geo.GridCone

/-! Contraction identities on simplicial chains of the grid. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

def fill : Chains ℤ (grid m n) d →ₗ[ℤ] Chains ℤ (grid m n) (d+1) := push cone

lemma diff_fill_zero (x : Chains ℤ (grid m n) 0) :
    diff (grid m n) 1 (fill x) = x - augmentation _ x • unit (initial m n) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b =>
    rw [map_add,map_add,map_add,a,b,add_smul,add_sub_add_comm]
  | single i a =>
    have t : Finsupp.single i a = a • unit i := by simp [unit]
    rw [t,map_smul,map_smul,map_smul,fill,push_unit,diff_unit]
    simp [sum_range_succ,cone_zero,cone_point,sub_eq_add_neg,smul_add]

lemma diff_fill (x : Chains ℤ (grid m n) (d+1)) :
    diff (grid m n) (d+2) (fill x) = x - fill (d:=d) (diff (grid m n) (d+1) x) := by
  have b (i : (grid m n) _⦋d+1⦌) :
      diff (grid m n) (d+2) (fill (unit i)) = unit i - fill (d:=d) (diff _ _ (unit i)) := by
    rw [show fill (unit i) = unit (cone i) from push_unit _ _,diff_unit,sum_range_succ',cone_zero,pow_zero,one_smul,add_comm _ (unit i)]
    simp only [cone_more,pow_succ,mul_neg_one,neg_smul,sum_neg_distrib,
      diff_unit,fill,map_sum,map_smul,push_unit,sub_eq_add_neg]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a c =>
    rw [map_add,map_add,map_add,map_add,a,c,add_sub_add_comm]
  | single i a =>
    rw [show Finsupp.single i a = a • unit i by simp [unit],map_smul,map_smul,b,smul_sub,map_smul,map_smul]

end External

end CapVolume
