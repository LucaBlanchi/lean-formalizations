module

public import Matrices.ProjectionKernel
public import Matrices.Frame
public import Matrices.LiftSpan
public import Matrices.ReducedIndependent

@[expose] public section


namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ReducedFrame.first {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}
    (h : ReducedFrame v w u) (i : Fin n) (hi : i.val = 0) : v i = w i := by
  rw [h.repr i, Finset.sum_eq_single i, h.diag, one_smul]
  · intro j _ hj
    rw [h.lower j i (by omega), zero_smul]
  · simp

theorem has_minimal_vector [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (h : span ℝ (L : Set E) = ⊤)
    (hd : 0 < Module.finrank ℝ E) :
    ∃ x ∈ L, x ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖ := by
  have := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  refine shortest_outside L {0} ?_
  by_contra! h0
  have sub : span ℝ (L : Set E) ≤ ⊥ := span_le.mpr (fun x hx => h0 x hx)
  rw [h] at sub
  exact top_ne_bot (le_bot_iff.mp sub)

theorem lift_reduced_basis {n : ℕ} (L : Submodule ℤ E) {x : E}
    (hx : x ∈ L) (hx0 : x ≠ 0) (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖)
    {v : Fin n → (ℝ ∙ x)ᗮ} (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = L.map (dropLine x)) :
    ∃ (y : Fin n → E) (t : Fin n → ℝ), (∀ i, |t i| ≤ 1/2) ∧
      (∀ i, y i = (v i : E) + t i • x) ∧
      LinearIndependent ℝ (Fin.cons x y : Fin (n+1) → E) ∧
      span ℤ (Set.range (Fin.cons x y : Fin (n+1) → E)) = L := by
  have hi (i : Fin n) : v i ∈ L.map (dropLine x) := by
    rw [← hs]
    exact subset_span (Set.mem_range_self _)
  choose y hy he hr using fun i => lift_projected L x hx (hi i)
  choose t ht ht' using hr
  refine ⟨y,t,ht,ht',?_,?_⟩
  · apply reduced_independent (ℝ ∙ x)ᗮ.orthogonalProjectionOnto.toLinearMap hx0 (dropLine_self x)
    exact (show (ℝ ∙ x)ᗮ.orthogonalProjectionOnto.toLinearMap ∘ y = v from funext he).symm ▸ hv
  · refine span_lifts_eq (dropLine x) hx ?_ y hy ?_
    · exact fun _ h => shortest_kernel L x hx hx0 hm h.1 h.2
    · rw [show (fun i => dropLine x (y i)) = v from funext he,hs]
end Matrices
