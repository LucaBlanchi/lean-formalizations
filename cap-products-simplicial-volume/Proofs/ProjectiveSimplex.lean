module

public import Proofs.Definitions
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

open scoped Simplicial
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

abbrev Body (m : ℕ) := StdSimplex ℝ (Fin (m+1))

set_option linter.deprecated false in
private theorem body_space (m : ℕ) :
    ContractibleSpace (Body m) ∧ CompactSpace (Body m) ∧ LocallyPathConnectedSpace (Body m) := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m+1))).toHomeomorph
  have he : Set.range (fun t : Body m => (t.weights : Fin (m+1) → ℝ)) =
      stdSimplex ℝ (Fin (m+1)) := by
    rw [StdSimplex.range_toFun_comp_weights, stdSimplex_eq_inter]
  have hc : Convex ℝ (Set.range (fun t : Body m => (t.weights : Fin (m+1) → ℝ))) := by
    rw [he]; exact convex_stdSimplex _ _
  have hn : (Set.range (fun t : Body m => (t.weights : Fin (m+1) → ℝ))).Nonempty :=
    Set.range_nonempty _
  have : CompactSpace (Set.range (fun t : Body m => (t.weights : Fin (m+1) → ℝ))) := by
    rw [he]; infer_instance
  have := hc.locallyPathConnectedSpace
  have := hc.contractibleSpace hn
  exact ⟨e.contractibleSpace, e.symm.compactSpace, e.symm.locallyPathConnectedSpace⟩

theorem contract (m : ℕ) : ContractibleSpace (Body m) := (body_space _).1
theorem compact (m : ℕ) : CompactSpace (Body m) := (body_space _).2.1

theorem sqrt_cont (g : Body m → ℂ) (hc : Continuous g) (hn : ∀ t, g t ≠ 0) :
    ∃ r : Body m → ℂ, Continuous r ∧ ∀ t, r t ^ 2 = g t := by
  have := contract m
  have := (body_space m).2.2
  have hi : IsSimplyConnected (Set.univ : Set (Body m)) := by
    have := (Homeomorph.Set.univ (Body m)).contractibleSpace
    unfold IsSimplyConnected
    infer_instance
  have h₀ : (0:ℂ) ∉ g '' Set.univ := by rintro ⟨x,_,hx⟩; exact hn x hx
  obtain ⟨r, hr, hs⟩ := Complex.exists_continuousOn_pow_eq hi isOpen_univ
    hc.continuousOn h₀ (by decide : 2 ≠ (0:ℕ))
  exact ⟨r, continuousOn_univ.mp hr, fun t => hs t⟩

theorem sqrt_num (z : ℂ) (hz : z ≠ 0) : ∃ w : ℂ, w^2=z := by
  obtain ⟨r, _, h⟩ := sqrt_cont (m := 0) (fun _ => z) continuous_const (fun _ => hz)
  exact ⟨_,h (StdSimplex.single 0)⟩

end
end CapVolume.Projective
