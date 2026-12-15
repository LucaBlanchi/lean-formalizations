module

public import Matrices.FrameBox
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section


namespace Matrices.ReducedFrame
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

theorem count_points (h : ReducedFrame v w u) {R : ℝ} (s : Finset E)
    (hs : ∀ x ∈ s, x ∈ span ℤ (Set.range v) ∧ ‖x‖ ≤ R) :
    s.card ≤ ∏ i, (⌊2 * R / ‖w i‖⌋₊ + 1) := by
  classical
  have hc (x : s) := (Submodule.mem_span_range_iff_exists_fun _).mp (hs x x.property).1
  choose c he using hc
  have hi : Function.Injective c := by
    intro x y heq
    apply Subtype.ext
    rw [← he x, ← he y, heq]
  have hb : ∀ z ∈ Finset.univ.image c, ‖∑ i, z i • v i‖ ≤ R := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    rw [he x]
    exact (hs x x.property).2
  simpa only [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe]
    using h.card_ball _ hb
end Matrices.ReducedFrame
