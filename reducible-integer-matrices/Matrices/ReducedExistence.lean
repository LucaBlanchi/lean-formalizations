module

public import Matrices.ReductionBasis
public import Matrices.FrameStep

@[expose] public section


namespace Matrices
open Submodule

/-- §2. Simultaneous integral generation, real independence and size reduction. -/
theorem exists_reduced_frame {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (hs : span ℝ (L : Set E) = ⊤)
    (hd : Module.finrank ℝ E = n) :
    ∃ (v w : Fin n → E) (u : Fin n → Fin n → ℝ),
      ReducedFrame v w u ∧ LinearIndependent ℝ v ∧ span ℤ (Set.range v) = L := by
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).mp hd
    refine ⟨0,0,0,?_,linearIndependent_empty_type,?_⟩
    · constructor <;> intro i <;> exact Fin.elim0 i
    · exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨x,hx,hx0,hm⟩ := has_minimal_vector L hs (by omega)
    have := FiniteDimensional.proper ℝ E
    have := projected_discrete L x hx
    obtain ⟨v,w,u,h,hv,hspan⟩ := ih (L.map (dropLine x)) (projected_full L x hs)
      (projected_dim x hd hx0)
    obtain ⟨y,t,ht,hy,hli,hgen⟩ := lift_reduced_basis L hx hx0 hm hv hspan
    refine ⟨_,_,_,extend_frame hx0 h ht hy ?_,hli,hgen⟩
    intro i hi
    apply projected_minimum L x hx hm _ (h.nz i)
    rw [← hspan, ← h.first i hi]
    exact subset_span (Set.mem_range_self _)
end Matrices
