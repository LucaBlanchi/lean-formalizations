module

public import Matrices.AdelicAdditiveTorus
public import Matrices.AdelicAdditiveAction

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

theorem diagonalAdele_injective (K : Type*) [Field K] [NumberField K] :
    Function.Injective (algebraMap K (AdeleRing (𝓞 K) K)) := by
  let w := Classical.choice (inferInstance : Nonempty (InfinitePlace K))
  let _ : Nontrivial (AdeleRing (𝓞 K) K) := ⟨0,1,fun h =>
    (zero_ne_one : (0 : w.Completion) ≠ 1) (congrArg (fun x : AdeleRing (𝓞 K) K => x.1 w) h)⟩
  exact (algebraMap K (AdeleRing (𝓞 K) K)).injective

def diagonalAdele_equiv (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (Fin n → K) ≃ adelicVectorLattice K n := Equiv.ofBijective
      (fun x => ⟨adelicDiagonalVector x,(adelicVectorLattice_mem _).mpr ⟨x,rfl⟩⟩)
      ⟨fun _ _ h => funext fun i => diagonalAdele_injective K (congrFun (congrArg Subtype.val h) i),
        fun z => by
          obtain ⟨x,hx⟩ := (adelicVectorLattice_mem _).mp z.property
          exact ⟨x,Subtype.ext hx⟩⟩

theorem adelicVectorCell_exact (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ExactCell (adelicVectorLattice K n) (adelicVectorCell K n) :=
  exactCell_product (Fin n) (additive_adele_exact (𝓞 K) K)

theorem adelicVectorCell_measurable (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurableSet (adelicVectorCell K n) :=
  exactCell_product_measurable (Fin n) (additiveAdeleCell_measurable (𝓞 K) K)

theorem adelic_torus_average (r : AdelicVector K n →+ AdelicVector K a) (hr : Measurable r)
    (hs : Function.Surjective r) (hΓ : ∀ x : Fin n → K, r (adelicDiagonalVector x) ∈ adelicVectorLattice K a)
    {f : AdelicVector K a → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in adelicVectorCell K n, ∑' q : Fin a → K, f (adelicDiagonalVector q + r x)
      ∂adelicVectorHaar K n) = ∫⁻ y, f y ∂adelicVectorHaar K a := by
  have H (z : AdelicVector K n) (hz : z ∈ adelicVectorLattice K n) :
      r z ∈ adelicVectorLattice K a := by
    obtain ⟨x,rfl⟩ := (adelicVectorLattice_mem _).mp hz
    exact hΓ x
  refine Eq.trans ?_ ((adelicVectorCell_exact K n).torus_periodization
    (adelicVectorCell_measurable K n) adelicVectorHaar_cell (adelicVectorCell_exact K a)
    (adelicVectorCell_measurable K a) adelicVectorHaar_cell r hr hs H hf)
  apply lintegral_congr
  intro x
  exact (diagonalAdele_equiv K a).tsum_eq (fun z => f (z.val + r x))

end
end Matrices
