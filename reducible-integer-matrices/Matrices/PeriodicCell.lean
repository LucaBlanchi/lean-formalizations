module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section


namespace Matrices

open MeasureTheory
open scoped ENNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {L : AddSubgroup E} [Countable ↥L] {s : Set E}

/-- Translating the argument by any vector preserves the integral over a
fundamental cell of the periods. The shift need not belong to the lattice. -/
theorem periodic_cell_translate (hs : IsAddFundamentalDomain L s μ)
    (f : E → ℝ≥0∞) (hf : ∀ (g : L) (x : E), f ((g : E) + x) = f x) (v : E) :
    (∫⁻ x in s, f (v + x) ∂μ) = ∫⁻ x in s, f x ∂μ := by
  have he := (measurePreserving_vadd v μ).setLIntegral_comp_emb
    (measurableEmbedding_const_vadd v) f s
  rw [Set.image_vadd] at he
  exact he.trans ((hs.vadd_of_comm v).setLIntegral_eq hs f hf)

/-- §2. For a surjection carrying L into K, translate in the source by
a lift of the desired shift. Surjectivity on lattices is unnecessary. -/
theorem periodic_cell_pullback {F : Type*} [AddCommGroup F] {K : AddSubgroup F}
    (hs : IsAddFundamentalDomain L s μ)
    (p : E →+ F) (hp : Function.Surjective p) (hL : ∀ g ∈ L, p g ∈ K)
    (f : F → ℝ≥0∞) (hf : ∀ (g : K) (y : F), f ((g : F) + y) = f y) (w : F) :
    (∫⁻ x in s, f (w + p x) ∂μ) = ∫⁻ x in s, f (p x) ∂μ := by
  obtain ⟨v, rfl⟩ := hp w
  have hper : ∀ (g : L) (x : E), f (p ((g : E) + x)) = f (p x) := by
    intro g x
    rw [map_add]
    exact hf ⟨p g, hL g g.property⟩ (p x)
  simpa only [map_add] using periodic_cell_translate hs (fun x => f (p x)) hper v

end Matrices
