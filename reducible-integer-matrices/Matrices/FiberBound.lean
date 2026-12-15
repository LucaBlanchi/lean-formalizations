module

public import Matrices.RationalSlice
public import Matrices.CellVolume

@[expose] public section


open MeasureTheory Metric Module Submodule
open scoped ENNReal
namespace Matrices

/-- Lemma 3 in Euclidean coordinates. The integral is normalized by the
ambient covolume. The projected cell contributes its volume in the numerator. -/
theorem fiber_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Submodule ℝ E} {Γ : AddSubgroup E} [Countable Γ]
    {u : Set E} {s : Set P} {t : Set Pᗮ} (hu : IsAddFundamentalDomain Γ u volume)
    (hu' : volume u ≠ ⊤)
    (hs : ExactCell (sectionGroup Γ P) s)
    (ht : ExactCell (Γ.map Pᗮ.orthogonalProjectionOnto.toLinearMap.toAddMonoidHom) t)
    (hms : MeasurableSet s) (hmt : MeasurableSet t)
    (F : E →+ P) (hF : Measurable F) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ) {z : E} (hz : z ∈ Γ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x in u, ∑' a : {x : Γ // x.val - z ∈ P},
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val.val + (F x : E))) /
      volume u ≤
    (volume t / volume u) * (if ‖z - (P.orthogonalProjectionOnto z : E)‖ ≤ R then
      ENNReal.ofReal R ^ finrank ℝ P * volume (closedBall (0 : P) 1) else 0) := by
  have he := cell_volume hu hs ht hms hmt
  have h0 := hu.measure_ne_zero (NeZero.ne _)
  have hh := rational_slice hu (exactCell_fundamental hs hms volume) F hF hsur hL hz hR
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm (volume t)]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply (ENNReal.mul_le_mul_iff_right h0 hu').mp
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ volume t from bot_le)
  rw [← mul_assoc, mul_comm (volume t) (volume s), ← he] at hm
  exact hm.trans (le_of_eq (by ac_rfl))
end Matrices
