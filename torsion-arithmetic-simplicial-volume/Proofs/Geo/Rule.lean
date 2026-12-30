module

public import Proofs.Geo.ModelEdge

/-! Building the universal cells one dimension at a time. -/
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

def rules : (d : ℕ) → Rule d := fun d => match d with
  | 0 => fun m n => unit (initial m n)
  | k+1 => fun m n => fill (modelEdge (rules k) m n)

def Certified (d : ℕ) := ∀ m n, m+n = d+1 →
    diff _ _ (rules (d+1) m n) = modelEdge (rules d) m n

lemma from_model (h : Certified d) (e : m+n = d+1) (u : Chains ℤ X m) (v : Chains ℤ Y n) :
    diff _ _ (applyRule (rules (d+1)) u v) = edge (rules d) u v := by
  induction u using induction_cell with
  | zero => simp [edge]
  | add a b g h =>
    simp only [edge,map_add,LinearMap.add_apply,smul_add] at g h ⊢
    rw [g,h,add_add_add_comm]
  | smul i t h =>
    simp only [edge,map_smul,LinearMap.smul_apply] at h ⊢
    rw [h,smul_add,smul_comm t]
  | base x =>
    induction v using induction_cell with
    | zero => simp [edge]
    | add a b g h =>
      simp only [edge,map_add,smul_add] at g h ⊢
      rw [g,h,add_add_add_comm]
    | smul i t h =>
      simp only [edge,map_smul] at h ⊢
      rw [h,smul_add,smul_comm t]
    | base y =>
      rw [apply_unit,push_diff (fun {_} => tile x y) (fun {_} => tile_face x y),h _ _ e]
      exact model_edge _ _ _

lemma edge_one (e : m+n = 1) (x : X _⦋m⦌) (y : Y _⦋n⦌) :
    augmentation _ (edge (rules 0) (unit x) (unit y)) = 0 := by
  have t {m n} (x : X _⦋m⦌) (y : Y _⦋n⦌) :
      augmentation _ (applyRule (rules 0) (unit x) (unit y)) = 1 := by
    rw [apply_unit,aug_push]
    exact aug_unit _
  rcases Nat.eq_zero_or_pos m with rfl|b
  · obtain rfl : n = 1 := by omega
    simp only [edge,diff_zero,map_zero,LinearMap.zero_apply,zero_add,pow_zero,one_smul,
      diff_unit,sum_range_succ,sum_range_zero,map_add,map_smul,t]
    norm_num
  obtain rfl : n = 0 := by omega
  obtain rfl : m = 1 := by omega
  simp only [edge,diff_zero,map_zero,smul_zero,add_zero,diff_unit,sum_range_succ,sum_range_zero,
    map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,t]
  norm_num

end External

end CapVolume
