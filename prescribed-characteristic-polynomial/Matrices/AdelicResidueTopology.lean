module

public import Matrices.AdelicIntegerMap
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

namespace Matrices
open IsDedekindDomain

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

instance completionInteger_topologicalRing : IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing ((Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))).integer))

theorem completionInteger_maximal_open :
    IsOpen (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :
      Set (v.adicCompletionIntegers K)) := by
  have h : IsOpen {x : v.adicCompletion K | Valued.v x < 1} := by
    simpa only [Valuation.restrict_lt_one_iff] using
      Valued.isOpen_ball (v.adicCompletion K) 1
  have he : (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :
      Set (v.adicCompletionIntegers K)) =
      Subtype.val ⁻¹' {x : v.adicCompletion K | Valued.v x < 1} := by
    ext x
    change x ∈ IsLocalRing.maximalIdeal _ ↔ Valued.v (x : v.adicCompletion K) < 1
    rw [IsLocalRing.mem_maximalIdeal]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one
  rw [he]
  exact h.preimage continuous_subtype_val

end Matrices

namespace Matrices
open IsDedekindDomain

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

instance completionResidue_topology :
    TopologicalSpace (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  inferInstanceAs (TopologicalSpace ((v.adicCompletionIntegers K) ⧸
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)))

theorem completionResidue_discrete :
    DiscreteTopology (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  exact QuotientAddGroup.discreteTopology (completionInteger_maximal_open (K := K) v)

/-- A dense subset of a discrete space meets every singleton. -/
theorem dense_discrete_surjective {X Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    (f : X → Y) (hf : DenseRange f) : Function.Surjective f := by
  intro y
  obtain ⟨x,hx⟩ := hf.exists_mem_open (isOpen_discrete ({y} : Set Y)) (Set.singleton_nonempty y)
  exact ⟨x,Set.mem_singleton_iff.mp hx⟩

end Matrices

namespace Matrices
open IsDedekindDomain

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem completionInteger_residue_surjective : Function.Surjective
    ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (completionIntegerMap (K := K) v)) := by
  have hc : Continuous (IsLocalRing.residue (v.adicCompletionIntegers K)) := continuous_quot_mk
  have hs := IsLocalRing.residue_surjective (R := v.adicCompletionIntegers K)
  have hd := hs.denseRange.comp (completionIntegerMap_dense (K := K) v) hc
  exact @dense_discrete_surjective _ _ _ (completionResidue_discrete (K := K) v) _ hd

theorem completionResidue_map_surjective : Function.Surjective
    (IsLocalRing.ResidueField.map (completionIntegerMap (K := K) v)) := by
  intro y
  obtain ⟨x,hx⟩ := completionInteger_residue_surjective (K := K) v y
  refine ⟨IsLocalRing.residue (v.valuation K).integer x, ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  exact hx

end Matrices
