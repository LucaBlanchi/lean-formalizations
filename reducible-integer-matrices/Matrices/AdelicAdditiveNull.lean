module

public import Mathlib.Topology.Metrizable.Urysohn
public import Matrices.AdelicAdditiveModulus

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped Classical Pointwise
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveCoordinate_null {B : Type*} [AddCommGroup B] [TopologicalSpace B] [T1Space B]
    {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (a : Fin n) (f : AdeleRing (𝓞 K) K →+ B) (hf : Continuous f)
    (p : Y → AdeleRing (𝓞 K) K) (hp : Continuous p) (h0 : p 0 = 0)
    (hi : ∀ y, f (p y) = 0 → y = 0) (hy : ¬ DiscreteTopology Y) :
    ∀ᵐ x ∂adelicVectorHaar K n, f (x a) ≠ 0 := by
  let S := {x : AdelicVector K n | f (x a) = 0}
  have hs : MeasurableSet S := (isClosed_singleton.preimage (hf.comp (continuous_apply a))).measurableSet
  suffices hh : adelicVectorHaar K n S = 0 by simpa [ae_iff,S] using hh
  by_contra h
  have hr : (adelicVectorHaar K n).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hσ : SigmaFinite (adelicVectorHaar K n) := by infer_instance
  have ht := Measure.sub_mem_nhds_zero_of_addHaar_pos (adelicVectorHaar K n) S hs (pos_of_ne_zero h)
  let q (y : Y) : AdelicVector K n := fun _ => p y
  have hq : Continuous q := continuous_pi fun _ => hp
  have hw : q ⁻¹' (S - S) ∈ 𝓝 (0:Y) := hq.continuousAt.preimage_mem_nhds (by
    rw [show q 0 = 0 from funext (fun _ => h0)];exact ht)
  apply hy
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [isOpen_iff_mem_nhds]
  rintro y (rfl : y = 0)
  refine mem_of_superset hw ?_
  rintro y ⟨x,hx,z,hz,he⟩
  apply hi
  change f (q y a) = 0
  rw [← he]; dsimp only; rw [Pi.sub_apply,map_sub,show f (x a) = 0 from hx,show f (z a) = 0 from hz,sub_zero]

end
end Matrices
