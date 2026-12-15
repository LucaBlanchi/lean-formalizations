module

public import Matrices.CosetOrbitDomain

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped Pointwise ENNReal
noncomputable section

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X}

 theorem relativeOrbitDomain_fundamental (H : Subgroup G) {D : Set X}
    (hD : MeasurableSet D) (hunique : ∀ x : X, ∃! g : G, g • x ∈ D) :
    IsFundamentalDomain H (relativeOrbitDomain D (rightCosetRepresentative H)) μ :=
  IsFundamentalDomain.mk'
    (relativeOrbitDomain_measurable hD (rightCosetRepresentative H)).nullMeasurableSet
    (relativeOrbitDomain_unique H D hunique)

 theorem coset_unfolding [SMulInvariantMeasure G X μ]
    (H : Subgroup G) {D E : Set X} (hD : MeasurableSet D)
    (hunique : ∀ x : X, ∃! g : G, g • x ∈ D)
    (hE : IsFundamentalDomain H E μ) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ (h : H) (x : X), f (h • x) = f x) :
    ∫⁻ x in E, f x ∂μ =
      ∫⁻ x in D, ∑' q : Quotient (QuotientGroup.rightRel H),
        f (rightCosetRepresentative H q • x) ∂μ := by
  have hD' : IsFundamentalDomain G D μ := IsFundamentalDomain.mk' hD.nullMeasurableSet hunique
  have hF := relativeOrbitDomain_fundamental (μ:=μ) H hD hunique
  exact (hE.setLIntegral_eq hF f hinv).trans
    (relative_unfolding hD' (rightCosetRepresentative H) (rightCosetRepresentative_injective H) hf)

end
end Matrices
