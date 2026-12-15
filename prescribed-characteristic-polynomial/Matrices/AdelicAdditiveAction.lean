module

public import Matrices.AdelicAdditiveVector
public import Matrices.AdelicAdditiveJacobian

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

abbrev adelicVectorLattice (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  additiveCopies (Fin n) (AdeleRing.principalSubgroup (𝓞 K) K)

theorem adelicVectorLattice_mem (x : AdelicVector K n) :
    x ∈ adelicVectorLattice K n ↔ ∃ a : Fin n → K, adelicDiagonalVector a = x := by
  constructor
  · intro h
    choose a ha using h
    exact ⟨a,funext ha⟩
  · rintro ⟨a,rfl⟩ i
    exact ⟨a i,rfl⟩

instance adelicVectorLattice_countable : Countable (adelicVectorLattice K n) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  choose a ha using fun z : adelicVectorLattice K n => (adelicVectorLattice_mem _).mp z.property
  exact Function.Injective.countable (f := a) (fun u v huv => Subtype.ext
    ((ha u).symm.trans ((congrArg adelicDiagonalVector huv).trans (ha v))))

def adelicImageVolume (g : AdelicGL K n) : ℝ≥0∞ :=
  adelicVectorHaar K n (adelicVectorAction g '' adelicVectorCell K n)

theorem adelicImageVolume_scale (g : AdelicGL K n) (S : Set (AdelicVector K n)) :
    adelicVectorHaar K n (adelicVectorAction g '' S) = adelicImageVolume g * adelicVectorHaar K n S :=
  additive_image_scale _ adelicVectorHaar_cell (adelicVectorAction g)
    (adelicVectorAction_continuous g) (adelicVectorAction_continuous g⁻¹) S

theorem adelicImageVolume_mul (g h : AdelicGL K n) :
    adelicImageVolume (g*h) = adelicImageVolume g * adelicImageVolume h := by
  have hh : ⇑(adelicVectorAction (g*h)) = (adelicVectorAction g) ∘ (adelicVectorAction h) := by
    funext x
    exact (mulVec_mulVec x g.val h.val).symm
  rw [adelicImageVolume,hh,Set.image_comp,adelicImageVolume_scale]
  rfl

theorem adelicImageVolume_of_diagonal (g : AdelicGL K n)
    (h : ∃ A : GL (Fin n) K, A.val.map (algebraMap K (AdeleRing (𝓞 K) K)) = g.val) :
    adelicImageVolume g = 1 := by
  obtain ⟨A,hA⟩ := h
  have hm (x : Fin n → K) : adelicVectorAction g (adelicDiagonalVector x) =
      adelicDiagonalVector (A.val *ᵥ x) := by
    funext i
    change (g.val *ᵥ adelicDiagonalVector x) i = _
    rw [← hA]
    exact ((algebraMap K (AdeleRing (𝓞 K) K)).map_mulVec A.val x i).symm
  have hg : (adelicVectorLattice K n).map (adelicVectorAction g).toAddMonoidHom =
      adelicVectorLattice K n := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,rfl⟩ := (adelicVectorLattice_mem _).mp hy
      exact (adelicVectorLattice_mem _).mpr ⟨_,(hm a).symm⟩
    · intro hx
      obtain ⟨a,rfl⟩ := (adelicVectorLattice_mem _).mp hx
      refine ⟨_,(adelicVectorLattice_mem _).mpr ⟨A.inv *ᵥ a,rfl⟩,?_⟩
      exact (hm _).trans (by rw [mulVec_mulVec,A.val_inv,one_mulVec])
  have he : ExactCell (adelicVectorLattice K n) (adelicVectorCell K n) :=
    exactCell_product (Fin n) (additive_adele_exact (𝓞 K) K)
  have hc : MeasurableSet (adelicVectorCell K n) :=
    exactCell_product_measurable (Fin n) (additiveAdeleCell_measurable (𝓞 K) K)
  exact (additive_image_invariant _ he hc adelicVectorHaar_cell (adelicVectorAction g)
    (adelicVectorAction_continuous g) (adelicVectorAction_continuous g⁻¹) hg _).trans
      adelicVectorHaar_cell

end
end Matrices
