module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace ProductRigidity

open ContinuousLinearMap
open scoped InnerProductSpace

variable {K E F G : Type*} [RCLike K]
  [NormedAddCommGroup E] [InnerProductSpace K E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace K F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace K G] [CompleteSpace G]

theorem adjoint_zero (A : E →L[K] F) {x : F} (h : A (adjoint A x) = 0) :
    adjoint A x = 0 := by
  apply (inner_self_eq_zero (𝕜 := K)).mp
  rw [adjoint_inner_left, h, inner_zero_right]

theorem adjoint_injective_on_image (A : E →L[K] F) {x : E} (h : adjoint A (A x) = 0) :
    A x = 0 := by
  apply (inner_self_eq_zero (𝕜 := K)).mp
  rw [← adjoint_inner_right, h, inner_zero_right]

noncomputable def lap (L : E →L[K] F) (R : F →L[K] G) : F →L[K] F :=
  L.comp (adjoint L) + (adjoint R).comp R

theorem solve_lap {L : E →L[K] F} {R : F →L[K] G}
    (hc : ∀ x, R (L x) = 0) {y : F} (hy : R (lap L R y) = 0) :
    R y = 0 ∧ L (adjoint L y) = lap L R y := by
  simp only [lap, add_apply, comp_apply, map_add, hc, zero_add] at hy
  have H := adjoint_zero R hy
  exact ⟨adjoint_injective_on_image R H, by simp only [lap, add_apply, comp_apply, H, add_zero]⟩

theorem lap_invertible [FiniteDimensional K F] {L : E →L[K] F} {R : F →L[K] G}
    (hc : ∀ x, R (L x) = 0) (hex : ∀ y, R y = 0 → ∃ z, L z = y) :
    (lap L R).IsInvertible := by
  have hi : Function.Injective (lap L R).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    change lap L R x = 0 at hx
    obtain ⟨hr, hl⟩ := solve_lap hc (y := x) (by rw [hx, map_zero])
    obtain ⟨z, hz⟩ := hex x hr
    apply (inner_self_eq_zero (𝕜 := K)).mp
    have hh := adjoint_zero L (hl.trans hx)
    exact calc
      ⟪x, x⟫_K = ⟪x, L z⟫_K := by rw [hz]
      _ = 0 := by rw [← adjoint_inner_left, hh, inner_zero_left]
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩

/-- A closed family in continuously varying exact complexes admits continuous
primitives. No smooth trivialisation or rank assertion is assumed. -/
theorem continuous_lift [FiniteDimensional K F]
    {L : ℝ → E →L[K] F} {R : ℝ → F →L[K] G} {y : ℝ → F}
    (hl : Continuous L) (hr : Continuous R) (hy : Continuous y)
    (hc : ∀ t x, R t (L t x) = 0)
    (hex : ∀ t z, R t z = 0 → ∃ x, L t x = z)
    (hz : ∀ t, R t (y t) = 0) :
    ∃ x : ℝ → E, Continuous x ∧ ∀ t, L t (x t) = y t := by
  let D := fun t => lap (L t) (R t)
  have hD : Continuous D := (hl.clm_comp (adjoint.continuous.comp hl)).add
    ((adjoint.continuous.comp hr).clm_comp hr)
  have hinv : ∀ t, (D t).IsInvertible := fun t => lap_invertible (hc t) (hex t)
  have cinv : Continuous (fun t => (D t).inverse) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hinv t).contDiffAt_map_inverse (n := 0)).continuousAt.comp (f := D) hD.continuousAt
  refine ⟨fun t => adjoint (L t) ((D t).inverse (y t)),
    (adjoint.continuous.comp hl).clm_apply (cinv.clm_apply hy), fun t => ?_⟩
  have h : lap (L t) (R t) ((D t).inverse (y t)) = y t :=
    ((hinv t).inverse_apply_eq.mp rfl).symm
  exact (solve_lap (hc t) (y := (D t).inverse (y t)) (by rw [h, hz])).2.trans h

end ProductRigidity
