module

public import Matrices.AdelicAdditiveTopology
public import Matrices.AdelicAdditiveProduct

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain 
noncomputable section

/-- Additive strong approximation and the exact product cell for a number field or ℚ,
using the same ambient adelic ring as its linear groups. -/
theorem additive_lattice (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [NumberField K] [Algebra R K] [IsFractionRing R K] [IsIntegralClosure R ℤ K]
    [Infinite R] [Ring.HasFiniteQuotients R] :
    DiscreteTopology (AdeleRing.principalSubgroup R K) ∧
    CompactSpace (AdeleRing R K ⧸ AdeleRing.principalSubgroup R K) ∧
    ExactCell (AdeleRing.principalSubgroup R K) (additiveAdeleCell R K) ∧
    IsCompact (closure (additiveAdeleCell R K)) ∧
    @MeasurableSet _ (borel (AdeleRing R K)) (additiveAdeleCell R K) := by
  let _ : MeasurableSpace (AdeleRing R K) := borel _
  let _ : BorelSpace (AdeleRing R K) := ⟨rfl⟩
  have hc := additiveAdeleCell_compact R K
  have he := additive_adele_exact R K
  exact ⟨additive_principal_discrete R K,exactCell_cocompact he hc,he,hc,
    additiveAdeleCell_measurable R K⟩

theorem additive_lattice_product (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [NumberField K] [Algebra R K] [IsFractionRing R K] [IsIntegralClosure R ℤ K]
    [Infinite R] [Ring.HasFiniteQuotients R] (ι : Type*) [Finite ι] :
    let Γ := additiveCopies ι (AdeleRing.principalSubgroup R K)
    let S := Set.pi (Set.univ : Set ι) fun _ => additiveAdeleCell R K
    DiscreteTopology Γ ∧ CompactSpace ((ι → AdeleRing R K) ⧸ Γ) ∧
    ExactCell Γ S ∧ IsCompact (closure S) ∧
    @MeasurableSet _ (borel (ι → AdeleRing R K)) S := by
  obtain ⟨hd,_,he,hc,hm⟩ := additive_lattice R K
  let _ : MeasurableSpace (AdeleRing R K) := borel _
  let _ : BorelSpace (AdeleRing R K) := ⟨rfl⟩
  let _ : MeasurableSpace (ι → AdeleRing R K) := borel _
  let _ : BorelSpace (ι → AdeleRing R K) := ⟨rfl⟩
  refine ⟨additiveCopies_discrete ι,exactCell_product_cocompact ι he hc,exactCell_product ι he,?_,
    exactCell_product_measurable ι hm⟩
  rw [closure_pi_set]
  exact isCompact_univ_pi fun _ => hc

theorem rational_additive_lattice (ι : Type*) [Finite ι] :
    let Γ := additiveCopies ι (AdeleRing.principalSubgroup ℤ ℚ)
    let S := Set.pi (Set.univ : Set ι) fun _ => additiveAdeleCell ℤ ℚ
    DiscreteTopology Γ ∧ CompactSpace ((ι → AdeleRing ℤ ℚ) ⧸ Γ) ∧
    ExactCell Γ S ∧ IsCompact (closure S) ∧ @MeasurableSet _ (borel (ι → AdeleRing ℤ ℚ)) S :=
  additive_lattice_product ℤ ℚ ι

theorem numberField_additive_lattice (K : Type*) [Field K] [NumberField K] (ι : Type*) [Finite ι] :
    let Γ := additiveCopies ι (AdeleRing.principalSubgroup (𝓞 K) K)
    let S := Set.pi (Set.univ : Set ι) fun _ => additiveAdeleCell (𝓞 K) K
    DiscreteTopology Γ ∧ CompactSpace ((ι → AdeleRing (𝓞 K) K) ⧸ Γ) ∧
    ExactCell Γ S ∧ IsCompact (closure S) ∧ @MeasurableSet _ (borel (ι → AdeleRing (𝓞 K) K)) S :=
  additive_lattice_product (𝓞 K) K ι

end
end Matrices
