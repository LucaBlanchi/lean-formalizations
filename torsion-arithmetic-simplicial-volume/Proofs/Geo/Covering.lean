module

public import Proofs.Geo.Transfer
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Actual topological covering maps and the fibers over singular simplices. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

open Convexity

abbrev Domain (m : ℕ) := StdSimplex ℝ (Fin (m+1))

set_option linter.deprecated false in
lemma domain_space (m : ℕ) :
    ContractibleSpace (Domain m) ∧ LocallyPathConnectedSpace (Domain m) := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m+1))).toHomeomorph
  have he : Set.range (fun t : Domain m => (t.weights : Fin (m+1) → ℝ)) =
      stdSimplex ℝ (Fin (m+1)) := by
    rw [StdSimplex.range_toFun_comp_weights, stdSimplex_eq_inter]
  have hc : Convex ℝ (Set.range (fun t : Domain m => (t.weights : Fin (m+1) → ℝ))) := by
    rw [he]; exact convex_stdSimplex _ _
  have hn : (Set.range (fun t : Domain m => (t.weights : Fin (m+1) → ℝ))).Nonempty :=
    Set.range_nonempty _
  have := hc.locallyPathConnectedSpace
  have := hc.contractibleSpace hn
  exact ⟨e.contractibleSpace,e.symm.locallyPathConnectedSpace⟩

abbrev singular (U : TopCat.{u}) := TopCat.toSSet.obj U

variable {U V : TopCat.{u}} {f : U ⟶ V}

def body (U : TopCat.{u}) (d : ℕ) : (singular U) _⦋d⦌ ≃ C(Domain d,U) :=
  TopCat.toSSetObjEquiv U (Opposite.op ⦋d⦌)

lemma body_comp (x : (singular U) _⦋d⦌) (t : Domain d) :
    body V d ((TopCat.toSSet.map f).app _ x) t = f (body U d x t) := rfl

lemma lifts (h : IsCoveringMap f) (x : (singular V) _⦋d⦌) (t : Domain d)
    (b : U) (l : f b = body V d x t) :
    ∃! y : (singular U) _⦋d⦌, body U d y t = b ∧ (TopCat.toSSet.map f).app _ y = x := by
  obtain ⟨c,g⟩ := domain_space d
  let a := body V d x
  have q := h.existsUnique_continuousMap_lifts a t b l
  obtain ⟨y,⟨u,v⟩,uniq⟩ := q
  let z := (body U d).symm y
  have s : body U d z = y := Equiv.apply_symm_apply _ _
  refine ⟨z,⟨by rw [s,u],?_⟩,?_⟩
  · apply (body V d).injective
    ext j
    rw [body_comp,s]
    exact congrFun v j
  rintro w ⟨p,r⟩
  refine (body U d).injective ?_
  rw [s]
  refine uniq _ ⟨p,?_⟩
  funext j
  exact congrArg (fun σ => body V d σ j) r

end External

end CapVolume
