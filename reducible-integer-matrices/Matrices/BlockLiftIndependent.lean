module

public import Matrices.BlockLiftSpan
public import Matrices.FrameIntBasis

@[expose] public section


namespace Matrices
open Submodule Module

variable {E F ι κ : Type*} [AddCommGroup E] [AddCommGroup F] {v : ι → E} {w : κ → E}

/-- Independence in the kernel combines with independence after projection. -/
theorem block_lift_independent {K : Type*} [CommRing K] [Module K E] [Module K F]
    (p : E →ₗ[K] F) (hv : LinearIndependent K v) (hz : ∀ i, p (v i) = 0)
    (hw : LinearIndependent K (p ∘ w)) : LinearIndependent K (Sum.elim v w) := by
  apply hv.sum_type (LinearIndependent.of_comp p hw)
  refine (Submodule.range_ker_disjoint hw).symm.mono_left (span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (hz i)

variable [Module ℝ E] [Module ℝ F] (p : E →ₗ[ℝ] F) {L : Submodule ℤ E}
    (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ (p ∘ w))
    (hs : span ℤ (Set.range v) = L ⊓ LinearMap.ker (p.restrictScalars ℤ))
    (hm : ∀ i, w i ∈ L)
    (hp : span ℤ (Set.range (p ∘ w)) = L.map (p.restrictScalars ℤ))

include hs hm hp in
theorem block_lift_span_sum : span ℤ (Set.range (Sum.elim v w)) = L := by
  have he : Set.range (Sum.elim v w) = Set.range v ∪ Set.range w := by
    ext x
    constructor
    · rintro ⟨i | j,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr j,rfl⟩
  rw [he, span_union]
  exact block_lift_span (p.restrictScalars ℤ) v w hs hm hp

/-- Concatenating a basis of the section and lifts of a projected basis. -/
noncomputable def blockLiftBasis : Basis (ι ⊕ κ) ℤ L := by
  have hz : ∀ i, p (v i) = 0 := by
    intro i
    have hi : v i ∈ span ℤ (Set.range v) := subset_span (Set.mem_range_self i)
    rw [hs] at hi
    exact hi.2
  exact frameIntBasis (block_lift_independent p hv hz hw) (block_lift_span_sum p hs hm hp)

@[simp] theorem blockLiftBasis_apply (i : ι ⊕ κ) :
    (blockLiftBasis p hv hw hs hm hp i : E) = Sum.elim v w i := by
  unfold blockLiftBasis
  exact frameIntBasis_apply _ _ _

end Matrices
