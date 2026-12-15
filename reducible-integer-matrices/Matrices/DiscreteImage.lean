module

public import Matrices.Shortest

@[expose] public section


namespace Matrices
open Metric

theorem discrete_of_finite_unit_ball {F : Type} [NormedAddCommGroup F]
    (M : Submodule ℤ F) (h : {y : F | y ∈ M ∧ ‖y‖ ≤ 1}.Finite) :
    DiscreteTopology M := by
  let D := {y : F | y ∈ M ∧ ‖y‖ ≤ 1} \ {0}
  have hd : D.Finite := h.sdiff
  have he : ({0} : Set M) = (fun x : M => (x : F)) ⁻¹' (ball 0 1 \ D) := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_sdiff, mem_ball,
      dist_zero_right, D, Set.mem_ofPred_eq, x.property, true_and]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hl,hn⟩
      exact Subtype.ext (by_contra fun hx => hn ⟨hl.le,hx⟩)
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [he]
  exact (isOpen_ball.sdiff hd.isClosed).preimage continuous_subtype_val

theorem discrete_image_of_lift {E F : Type} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] (L : Submodule ℤ E) [DiscreteTopology L]
    (p : E →ₗ[ℤ] F) (R : ℝ)
    (lift : ∀ x ∈ L, ‖p x‖ ≤ 1 → ∃ y ∈ L, p y = p x ∧ ‖y‖ ≤ R) :
    DiscreteTopology (L.map p) := by
  apply discrete_of_finite_unit_ball
  apply ((finite_lattice_ball L R).image p).subset
  rintro _ ⟨⟨x,hx,rfl⟩,hp⟩
  obtain ⟨y,hy,he,hr⟩ := lift x hx hp
  exact ⟨y,⟨hy,hr⟩,he⟩
end Matrices
