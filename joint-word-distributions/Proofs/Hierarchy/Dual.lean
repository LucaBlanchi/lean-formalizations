module
public import Proofs.Hierarchy.Binary
public import Proofs.Test
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Module
theorem some_functional (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ L : Dual F K, L ≠ 0 := by
  let e : K ≃ₗ[F] Dual F K := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  exact ⟨e 1,by rw [← map_zero e];exact e.injective.ne one_ne_zero⟩

theorem hits_one {L : Dual F K} (h : L ≠ 0) : ∃ t, L t = 1 := by
  by_contra! h'
  exact h (LinearMap.ext fun x => (bit (L x)).resolve_right (h' x))

/-- The nondegenerate pairing L(xy) transfers a simultaneous change of
basis on a family of central probes to the primal inputs. -/
theorem contragredient {L : Dual F K} (h : L ≠ 0) (S : K ≃ₗ[F] K) :
    ∃ T : K ≃ₗ[F] K, ∀ x y, L (S x*T y) = L (x*y) := by
  let M : K →ₗ[F] Dual F K := {
    toFun := fun y => L.comp (LinearMap.mulRight F y)
    map_add' := by intro x y;ext t; simp [mul_add]
    map_smul' := by intro c x;ext t; simp }
  have inj : Function.Injective M := by
    intro x y he
    by_contra ne
    obtain ⟨t,ht⟩ := hits_one h
    let u := t/(x-y)
    have hh : L (u*x) = L (u*y) := DFunLike.congr_fun he u
    have hz : L (u*(x-y)) = 0 := by rw [mul_sub,map_sub,hh,sub_self]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne),ht] at hz
    exact one_ne_zero hz
  let e : Dual F K ≃ₗ[F] K := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  let N := LinearEquiv.ofInjectiveEndo (e.toLinearMap.comp M) (e.injective.comp inj)
  let D := N.trans e.symm
  have hd (x : K) : D x = M x := e.symm_apply_apply _
  refine ⟨D.trans (S.dualMap.symm.trans D.symm),fun x y => ?_⟩
  let z := D.symm (S.dualMap.symm (D y))
  have hz : S.dualMap (M z) = M y := by
    rw [← hd,← hd]
    unfold z
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun hz x

end TwoProfiles
