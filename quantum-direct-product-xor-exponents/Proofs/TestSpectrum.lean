module

public import Proofs.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Testing positivity only on invariant subspaces that generate the visible directions. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {X : Type} [Fintype X]


theorem spectral_test {A : End X} (ha : self A) (v : Vec X) (hv : v ∈ good A) :
    0 ≤ dot (A v) v := by
  let e : EuclideanSpace ℝ X ≃ₗ[ℝ] Vec X := WithLp.linearEquiv 2 ℝ _
  let D := e.symm.toLinearMap.comp (A.comp e.toLinearMap)
  have he (u : EuclideanSpace ℝ X) : e (D u) = A (e u) := e.apply_symm_apply _
  have hx (u w : EuclideanSpace ℝ X) : inner ℝ u w = dot (e u) (e w) := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun _ _ => Real.inner_apply _ _
  have hd : D.IsSymmetric := by
    intro x y
    rw [hx,hx,he,he,ha]
  let B := hd.eigenvectorBasis rfl
  let p := e.symm v
  have ht : dot (A v) v = inner ℝ (D p) p := by
    rw [hx,he,show e p=v from e.apply_symm_apply _]
  rw [ht]
  conv => rhs;arg 2;rw [← B.sum_repr p,map_sum]
  rw [sum_inner]
  apply sum_nonneg
  intro i _
  let c := hd.eigenvalues rfl i
  have hb : D (B i) = c • B i := hd.apply_eigenvectorBasis rfl i
  rw [map_smul,hb,real_inner_smul_left,real_inner_smul_left, B.repr_apply_apply]
  by_cases h : c < 0
  · have hh : A (e (B i)) = c • e (B i) := by rw [←he,hb,map_smul]
    have hzero := hv _ _ h hh
    rw [hx,show e p=v from e.apply_symm_apply _,hzero]
    simp
  rw [mul_left_comm]
  exact mul_nonneg (not_lt.mp h) (mul_self_nonneg _)

end DirectProduct.Layers
