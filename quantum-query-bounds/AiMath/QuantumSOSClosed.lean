module

public import AiMath.QuantumSOSCompact
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace AiMath.Quantum
open Matrix Filter Topology
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual SOS cone associated to the range of a real orthogonal
projection is closed. Convergent diagonals have bounded Gram representatives;
compactness, rather than a general closed-image claim, supplies the limit. -/
theorem isSOS_range_isClosed (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P) :
    IsClosed {p : ι → ℝ | isSOS (LinearMap.range P.mulVecLin) p} := by
  apply SequentialSpace.isClosed_of_seq
  intro u p hu hup
  have hc : IsCompact (insert p (Set.range u)) := hup.isCompact_insert_range
  have hsum : Continuous (fun v : ι → ℝ => ∑ i, v i) := by fun_prop
  obtain ⟨M,hM⟩ := (hc.image hsum).bddAbove
  let T : Set (ι → ℝ) := Matrix.diag '' supportedGramSlice P M
  have hTc : IsCompact T := (supportedGramSlice_isCompact P M).image (by fun_prop)
  have huT : ∀ n, u n ∈ T := by
    intro n
    obtain ⟨K,hK,hs,hd⟩ := (isSOS_range_iff_supported_gram P hPt hP (u n)).mp (hu n)
    refine ⟨K, ⟨hK,hs,?_⟩, ?_⟩
    · intro i
      have hnon : ∀ j, 0 ≤ u n j := isSOS_nonneg _ _ (hu n)
      have hi : u n i ≤ ∑ j, u n j :=
        Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
      have hb : (∑ j, u n j) ≤ M := hM ⟨u n, Set.mem_insert_of_mem _ ⟨n,rfl⟩,rfl⟩
      rw [hd i]
      exact hi.trans hb
    · exact funext hd
  have hpT : p ∈ T := hTc.isClosed.mem_of_tendsto hup (Filter.Eventually.of_forall huT)
  obtain ⟨K,hK,hd⟩ := hpT
  apply (isSOS_range_iff_supported_gram P hPt hP p).mpr
  refine ⟨K,hK.1,hK.2.1,?_⟩
  intro i
  exact congrFun hd i

#print axioms isSOS_range_isClosed
end AiMath.Quantum
