module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace ProductRigidity

variable {K V B : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup B] [NormedSpace K B]

/-- Pair b against f(x), with x in the first factor. -/
noncomputable def test (m : B →L[K] B →L[K] B) (f : V →L[K] B)
    (w : B →L[K] K) : B →L[K] V →L[K] K :=
  ((ContinuousLinearMap.compL K B B K w).comp (m.comp f)).flip

noncomputable def retract (m : B →L[K] B →L[K] B) (f : V →L[K] B)
    (w : B →L[K] K) : B →L[K] V :=
  ((test m f w).comp f).inverse.comp (test m f w)

variable {m : B →L[K] B →L[K] B} {f : V →L[K] B} {w : B →L[K] K}
    {μ : V →L[K] V →L[K] V}

theorem continuous_retract [CompleteSpace V] {F : ℝ → V →L[K] B} {W : ℝ → B →L[K] K}
    (hf : Continuous F) (hw : Continuous W) (hp : ∀ t, ((test m (F t) (W t)).comp (F t)).IsInvertible) :
    Continuous (fun t => retract m (F t) (W t)) := by
  have ht : Continuous (fun t => test m (F t) (W t)) :=
    (ContinuousLinearMap.flipₗᵢ K V B K).continuous.comp
      (((ContinuousLinearMap.compL K B B K).continuous.comp hw).clm_comp
        (continuous_const.clm_comp hf))
  have hi : Continuous (fun t => ((test m (F t) (W t)).comp (F t)).inverse) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hp t).contDiffAt_map_inverse (n := 0)).continuousAt.comp (f := fun s => (test m (F s) (W s)).comp (F s))
        (ht.clm_comp hf).continuousAt
  exact hi.clm_comp ht

variable (hp : ((test m f w).comp f).IsInvertible)
include hp

theorem retract_left (x : V) : retract m f w (f x) = x :=
  hp.inverse_apply_eq.mpr rfl

theorem by_testing {b : B} {y : V} :
    retract m f w b = y ↔ ∀ x, w (m (f x) b) = w (m (f x) (f y)) := by
  change ((test m f w).comp f).inverse (test m f w b) = y ↔ _
  rw [hp.inverse_apply_eq]
  exact ⟨fun h x => DFunLike.congr_fun h x, fun h => ContinuousLinearMap.ext h⟩

theorem test_retract (b : B) (x : V) :
    w (m (f x) b) = w (m (f x) (f (retract m f w b))) :=
  (by_testing hp).mp rfl x

theorem retract_intertwine {A : V →L[K] V} {D : B →L[K] B}
    (hd : ∀ x, D (f x) = f (A x))
    (hadj : ∀ x, ∃ z, ∀ b, w (m (f x) (D b)) = w (m (f z) b))
    (b : B) : retract m f w (D b) = A (retract m f w b) := by
  apply (by_testing hp).mpr
  intro x
  obtain ⟨z, hz⟩ := hadj x
  rw [← hd, hz, hz, test_retract hp b z]

variable (hm : ∀ x y, f (μ x y) = m (f x) (f y))
    (ha : ∀ a b c, m (m a b) c = m a (m b c))
include hm ha

theorem retract_mul_left (x : V) (b : B) :
    retract m f w (m (f x) b) = μ x (retract m f w b) := by
  apply (by_testing hp).mpr
  intro y
  rw [hm, ← ha, ← ha (f y) (f x), ← hm]
  exact test_retract hp _ _

/-- A trace twisted by the parity automorphism suffices. -/
theorem retract_mul_right
    (ht : ∀ y, ∃ z, ∀ b, w (m b (f y)) = w (m (f z) b)) (b : B) (x : V) :
    retract m f w (m b (f x)) = μ (retract m f w b) x := by
  apply (by_testing hp).mpr
  intro y
  obtain ⟨z, hz⟩ := ht x
  rw [hm, ← ha, ← ha (f y) (f _), hz, hz,
      ← ha (f z), ← ha (f z) (f y), ← hm]
  exact test_retract hp _ _

end ProductRigidity
