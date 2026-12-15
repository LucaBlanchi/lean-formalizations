module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

@[expose] public section


open MeasureTheory
namespace Matrices

variable {E : Type*} [AddCommGroup E]

/-- Every coset of the additive subgroup has a unique representative in s. -/
def ExactCell (Γ : AddSubgroup E) (s : Set E) : Prop :=
  ∀ x : E, ∃! a : Γ, a.val + x ∈ s

theorem exactCell_fundamental [MeasurableSpace E] {Γ : AddSubgroup E} {s : Set E}
    (hs : ExactCell Γ s) (hm : MeasurableSet s) (μ : Measure E) :
    IsAddFundamentalDomain Γ s μ :=
  IsAddFundamentalDomain.mk' hm.nullMeasurableSet hs

end Matrices
