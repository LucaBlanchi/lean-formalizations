module

public import Matrices.Reduction
public import Matrices.EigenSubset
public import Matrices.SplitCount

@[expose] public section


namespace Matrices
open Finset
noncomputable section

def cyclicCount (n m : ℕ) (b : Body) (T : ℝ) :=
  (family b T (fun A : Mat (n+1) => CyclicPower m A)).card

theorem remainder_le (n : ℕ) (hn : 2 ≤ n+1) (b : Body) (T : ℝ) :
    reducibleCount (n+1) b T - eigenvalueCount (n+1) b T ≤
      splitCount (n+1) b T +
      ∑ m ∈ Icc 2 ((n+1)/2), (defectCount n m b T + cyclicCount n m b T) := by
  classical
  rw [← card_reducible_without_integer_root hn]
  let S := family b T (fun A : Mat (n+1) => CoprimeSplit A.charpoly)
  let U := fun m => family b T (fun A : Mat (n+1) => PrimaryDefect m A) ∪
    family b T (fun A : Mat (n+1) => CyclicPower m A)
  let I := Icc 2 ((n+1)/2)
  refine le_trans (b := (S ∪ I.biUnion U).card) (card_le_card ?_) ?_
  · intro A h
    obtain ⟨ha,hr,hno⟩ := mem_family.mp h
    apply mem_union.mpr
    rcases reduction_without_root ha hr hno with h|⟨m,hm,h⟩
    · exact Or.inl (mem_family.mpr ⟨ha,h⟩)
    · refine Or.inr (mem_biUnion.mpr ⟨m,hm,mem_union.mpr ?_⟩)
      exact h.imp (fun e => mem_family.mpr ⟨ha,e⟩) (fun e => mem_family.mpr ⟨ha,e⟩)
  · refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le _ _)

end
end Matrices
