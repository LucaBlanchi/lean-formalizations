module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators ComplexConjugate

private noncomputable def familyLinearMap {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (u : Ω → EuclideanSpace ℂ κ) : (Ω → ℂ) →ₗ[ℂ] EuclideanSpace ℂ κ where
  toFun c := ∑ x, c x • u x
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, mul_smul]

private theorem familyLinearMap_norm_eq {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (u v : Ω → EuclideanSpace ℂ κ)
    (h : ∀ x y, inner ℂ (u x) (u y) = inner ℂ (v x) (v y)) (c : Ω → ℂ) :
    ‖familyLinearMap u c‖ = ‖familyLinearMap v c‖ := by
  have hi : inner ℂ (familyLinearMap u c) (familyLinearMap u c) =
      inner ℂ (familyLinearMap v c) (familyLinearMap v c) := by
    simp only [familyLinearMap, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hh : ‖familyLinearMap u c‖^2 = ‖familyLinearMap v c‖^2 := by exact_mod_cast hi
  nlinarith [norm_nonneg (familyLinearMap u c), norm_nonneg (familyLinearMap v c)]

/-- Equal Gram matrices of two finite families are sufficient for a single
input-independent unitary to map the first family to the second. -/
theorem exists_unitary_of_equal_gram {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (u v : Ω → EuclideanSpace ℂ κ)
    (h : ∀ x y, inner ℂ (u x) (u y) = inner ℂ (v x) (v y)) :
    ∃ U : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ, ∀ x, U (u x) = v x := by
  classical
  let X := familyLinearMap u
  let Y := familyLinearMap v
  have hnorm (c : Ω → ℂ) : ‖X c‖ = ‖Y c‖ := familyLinearMap_norm_eq u v h c
  have hker (c : Ω → ℂ) (hc : X c = 0) : Y c = 0 := by
    apply norm_eq_zero.mp
    rw [← hnorm, hc, norm_zero]
  let pre (z : LinearMap.range X) : Ω → ℂ := Classical.choose z.property
  have hpre (z : LinearMap.range X) : X (pre z) = z := Classical.choose_spec z.property
  let F (z : LinearMap.range X) := Y (pre z)
  have hF (z : LinearMap.range X) (c : Ω → ℂ) (hc : X c = z) : F z = Y c := by
    have hz : X (pre z - c) = 0 := by rw [map_sub, hpre, hc, sub_self]
    have hh := hker (pre z - c) hz
    rw [map_sub, sub_eq_zero] at hh
    exact hh
  let L : LinearMap.range X →ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
    { toFun := F
      map_add' := by
        intro z w
        rw [hF (z+w) (pre z+pre w) (by simp [hpre]), map_add]
      map_smul' := by
        intro a z
        rw [hF (a • z) (a • pre z) (by simp [hpre]), map_smul]
        rfl
      norm_map' := by
        intro z
        change ‖Y (pre z)‖ = ‖(z : EuclideanSpace ℂ κ)‖
        rw [← hnorm, hpre] }
  let U := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective L.extend.injective)
  refine ⟨U, fun x => ?_⟩
  let c : Ω → ℂ := Pi.single x 1
  have hc : X c = u x := by simp [X, c, familyLinearMap, Pi.single_apply]
  have hd : Y c = v x := by simp [Y, c, familyLinearMap, Pi.single_apply]
  have hx : u x ∈ LinearMap.range X := ⟨c, hc⟩
  change L.extend (u x) = v x
  rw [LinearIsometry.extend_apply L ⟨u x, hx⟩]
  exact (hF ⟨u x, hx⟩ c hc).trans hd

#print axioms exists_unitary_of_equal_gram
end AiMath.Quantum
