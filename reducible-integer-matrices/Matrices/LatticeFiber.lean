module

public import Matrices.FiberBound
public import Matrices.FullCell
public import Matrices.SectionFull
public import Matrices.ProjectionFull
public import Matrices.ProjectionDiscrete

@[expose] public section


open MeasureTheory Submodule Metric Module
open scoped ENNReal
namespace Matrices

/-- Lemma 3 for an arbitrary Euclidean lattice and an endomorphism
with range P, expressed as a surjection onto P. -/
theorem lattice_fiber {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] (hΓ : span ℝ (Γ : Set E) = ⊤)
    {P : Submodule ℝ E} (F : E →ₗ[ℝ] P) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ)
    {u : Set E} (hu : IsAddFundamentalDomain Γ.toAddSubgroup u volume)
    {z : E} (hz : z ∈ Γ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x in u, ∑' a : {x : Γ // x.val - z ∈ P},
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val.val + (F x : E))) /
      volume u ≤
    (addCovolume (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)).toAddSubgroup
      Pᗮ volume / volume u) * (if ‖Pᗮ.orthogonalProjectionOnto z‖ ≤ R then
      ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1) else 0) := by
  let L := Γ.comap (P.subtype.restrictScalars ℤ)
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have hl := section_full Γ P hΓ F hsur hL
  have : DiscreteTopology L := section_discrete Γ P
  have : DiscreteTopology Δ := projection_discrete Γ P hl
  have : IsZLattice ℝ Γ := ⟨hΓ⟩
  have : IsZLattice ℝ Δ := ⟨projection_full Γ P hΓ⟩
  have : Countable Γ.toAddSubgroup := inferInstanceAs (Countable Γ)
  have : Countable Δ.toAddSubgroup := inferInstanceAs (Countable Δ)
  obtain ⟨s,hms,hs,_⟩ := full_cell L hl volume
  obtain ⟨t,hmt,ht,_⟩ := full_cell Δ (projection_full Γ P hΓ) volume
  obtain ⟨v,hmv,hv,hfin⟩ := full_cell Γ hΓ volume
  have hu' : volume u ≠ ⊤ := by
    rw [hu.measure_eq (exactCell_fundamental hv hmv volume)]
    exact hfin
  have he := (exactCell_fundamental ht hmt volume).covolume_eq_volume volume
  rw [he, ← norm_sub_projection]
  exact fiber_bound hu hu' hs ht hms hmt F.toAddMonoidHom
    F.continuous_of_finiteDimensional.measurable hsur hL hz hR
end Matrices
