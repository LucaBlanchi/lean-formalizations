module

public import Proofs.Geo.Rule

/-! Leibniz identity for the resulting external product of integral chains. -/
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

lemma edge_square (h : Certified d) (e : m+n = d+2)
    (u : Chains ℤ X m) (v : Chains ℤ Y n) :
    diff _ _ (edge (rules (d+1)) u v) = 0 := by
  rw [edge,map_add,map_smul]
  cases m with
  | zero =>
    rw [diff_zero,map_zero,LinearMap.zero_apply,map_zero,zero_add,pow_zero,one_smul,
      from_model h (by omega),edge,diff_zero,square,map_zero,LinearMap.zero_apply,map_zero,
      smul_zero,zero_add]
  | succ m =>
    rw [from_model h (by omega),edge,square,map_zero,LinearMap.zero_apply,zero_add]
    cases n with
    | zero => simp only [diff_zero,map_zero,smul_zero,zero_add]
    | succ n =>
      rw [from_model h (by omega),edge,square,map_zero,smul_zero,add_zero,pow_succ,
        mul_neg_one,neg_smul]
      exact add_neg_cancel _

lemma certified (d : ℕ) : Certified d := by
  induction d with
  | zero =>
    intro m n e
    change diff _ _ (fill (modelEdge (rules 0) m n)) = _
    rw [diff_fill_zero,modelEdge,edge_one e,zero_smul,sub_zero]
  | succ d h =>
    intro m n e
    change diff _ _ (fill (modelEdge (rules (d+1)) m n)) = _
    rw [diff_fill,modelEdge,edge_square h e,map_zero,sub_zero]

def cross (d : ℕ) : Chains ℤ X m →ₗ[ℤ] Chains ℤ Y n →ₗ[ℤ] Chains ℤ (pair X Y) d :=
  applyRule (rules d)

lemma cross_boundary (e : m+n = d+1) (u : Chains ℤ X m) (v : Chains ℤ Y n) :
    diff _ _ (cross (d+1) u v) =
    cross d (diff _ _ u) v + (-1:ℤ)^m • cross d u (diff _ _ v) :=
  from_model (certified d) e u v

lemma cross_closed (e : m+n = d) {u : Chains ℤ X m} {v : Chains ℤ Y n}
    (a : RelativeCycle ⊥ u) (b : RelativeCycle ⊥ v) :
    RelativeCycle ⊥ (cross d u v) := by
  rw [closed] at a b ⊢
  cases d with
  | zero => exact diff_zero _
  | succ d =>
    rw [cross_boundary e,a,b,map_zero,LinearMap.zero_apply,map_zero,smul_zero,zero_add]

end External

end CapVolume
