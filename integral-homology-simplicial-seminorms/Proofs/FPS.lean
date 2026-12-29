module

public import Proofs.Alternation
public import Proofs.Restriction

@[expose] public section

namespace ZeroSeminorm
namespace Bar

noncomputable section

universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] {n : ℕ}

/-- The external Frigerio–Pozzetti–Sisto input after precomposition by
alternation. The bound is tested on individual (n+1)-simplices only. -/
structure FPS (φ : H →* G) (n : ℕ) where
  A : Averager H
  Θ : (C H n →ₗ[ℝ] ℝ) →ₗ[ℝ] C G n →ₗ[ℝ] ℝ
  restrict : ∀ f, ∃ g : Co H n, ∀ c, Θ f (induced φ n c) - f (A.alt n c) = g c
  bounded : ∀ f : Co H n, ∃ g : Co G n, ∀ c, Θ f.toLinearMap c = g c
  k : ℕ
  tests : Fin k → C H n
  M : ℝ
  nonneg : 0 ≤ M
  estimate : ∀ (f : C H n →ₗ[ℝ] ℝ) (u : Co H (n+1)), (∀ t, f (bd H n t) = u t) →
    ∀ x : Fin (n+2) → G, ‖Θ f (bd G n (gen x))‖ ≤ M * (‖u‖ + ‖fun l => f (tests l)‖)

theorem fps_section (φ : H →* G) (n : ℕ) (d : FPS φ n) :
    ∃ S : EH (bd H n) →L[ℝ] EH (bd G n), ∀ x,
      restrictEH (bd H n) (bd G n) (induced φ n) (induced φ (n+1)) (induced_bd φ) (S x) = x := by
  refine restriction _ _ _ _ _ d.Θ ?_ d.bounded d.tests d.M d.nonneg ?_
  · intro f u hu
    obtain ⟨g,hg⟩ := d.restrict f
    refine ⟨g - u.comp (d.A.prism n),fun t => ?_⟩
    have h := hg (bd H n t)
    rw [d.A.bd_correction,map_sub,hu,hu] at h
    rw [sub_apply,ContinuousLinearMap.comp_apply,← h]
    abel
  · intro f u hu t
    refine Chain.bound (f := (d.Θ f).comp (bd G n).toLinearMap) ?_ t
    intro a
    rw [← gen_unit]
    exact d.estimate f u hu _

theorem fps_transfer (φ : H →* G) (n : ℕ) (d : FPS φ n)
    (h : Large (HBound H n)) : Large (HBound G n) := by
  obtain ⟨S,hS⟩ := fps_section φ n d
  have hs : Function.LeftInverse (restrictEH (bd H n) (bd G n)
      (induced φ n) (induced φ (n+1)) (induced_bd φ)) S := hS
  exact (large_iff _ _ _).mpr (((large_iff _ _ _).mp h).transfer S hs.injective)

end
end Bar
end ZeroSeminorm
