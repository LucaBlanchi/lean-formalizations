module

public import Matrices.AdelicPrincipalDomain

@[expose] public section

namespace Matrices
open Set MeasureTheory
noncomputable section

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

 theorem exists_measurable_exact_domain [LindelofSpace X] [Nonempty X]
    [Countable G] [MeasurableSpace X] [BorelSpace X] [MeasurableConstSMul G X]
    (hl : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ g : G, g • y ∈ U → g = 1) :
    ∃ D : Set X, MeasurableSet D ∧ ∀ x : X, ∃! g : G, g • x ∈ D := by
  obtain ⟨U,hU,hc,hs⟩ := exists_open_small_cover hl
  refine ⟨firstOrbitDomain (G := G) U,firstOrbitDomain_measurable U
    (fun n => (hU n).measurableSet),firstOrbitDomain_unique U ?_ hs⟩
  intro x
  obtain ⟨n,hn⟩ := hc x
  exact ⟨n,1,by simpa only [one_smul] using hn⟩

 theorem principalGL_exact_domain (R K : Type*) [CommRing R]
    [IsDedekindDomain R] [Field K] [NumberField K] [Algebra R K]
    [IsFractionRing R K] [IsIntegralClosure R ℤ K] [Infinite R]
    [Ring.HasFiniteQuotients R] (n : ℕ) :
    ∃ D : Set (GeneralAdelicGL R K n), MeasurableSet D ∧
      ∀ x : GeneralAdelicGL R K n, ∃! g : principalGL R K n, g • x ∈ D :=
  exists_measurable_exact_domain (discrete_subgroup_local (principalGL R K n))

end
end Matrices
