module

public import Matrices.Counts
public import Matrices.RegionShift

@[expose] public section


namespace Matrices

/-- §4, finite reduction for both bodies. The split count includes all
coprime splits with degrees at least two, even with repeated factors. -/
theorem defect_le_split (n m : ℕ) (b : Body) (T : ℝ) :
    defectCount n m b T * ⌊T⌋.toNat ≤ splitCount (n+1) b (2*T) := by
  unfold defectCount splitCount
  rw [← shifts_card]
  refine noncyclic_count (m := m) 0 _ _ _ (fun A h => (mem_family.mp h).2)
    (fun t h => (shifts_spec h).1) ?_
  intro A h t ht hs
  obtain ⟨z,rfl,hz⟩ := (shifts_spec ht).2
  exact mem_family.mpr ⟨inRegion_shift (mem_family.mp h).1 0 z hz, hs⟩

end Matrices
