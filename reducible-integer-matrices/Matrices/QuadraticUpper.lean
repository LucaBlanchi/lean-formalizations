module

public import Matrices.Remainder
public import Matrices.Patterns

@[expose] public section


namespace Matrices
open Polynomial Finset

theorem smaller_split {n : ℕ} {A : Mat n} (h : CoprimeSplit A.charpoly) :
    ∃ k ∈ Icc 2 (n/2), HasSplit k (n-k) A.charpoly := by
  obtain ⟨u,v,hu,hv,hc,ku,kv,eq⟩ := h
  have hn := Matrix.charpoly_natDegree_eq_dim A
  rw [eq,natDegree_mul hu.ne_zero hv.ne_zero,Fintype.card_fin] at hn
  rcases le_total u.natDegree v.natDegree with h|h
  · exact ⟨u.natDegree,mem_Icc.mpr ⟨ku,by omega⟩,u,v,hu,hv,hc,rfl,by omega,eq⟩
  · exact ⟨v.natDegree,mem_Icc.mpr ⟨kv,by omega⟩,v,u,hv,hu,hc.symm,rfl,by omega,
      eq.trans (mul_comm _ _)⟩

theorem split_le_quadratic (n : ℕ) (b : Body) (T : ℝ) :
    splitCount n b T ≤ patternCount n ![2,n-2] b T false +
      ∑ k ∈ Icc 3 (n/2), splitDegreeCount n k (n-k) b T := by
  classical
  rw [patternCount_two]
  let S := fun k => family b T (fun A : Mat n => HasSplit k (n-k) A.charpoly)
  refine le_trans (b := (S 2 ∪ (Icc 3 (n/2)).biUnion S).card) (card_le_card ?_) ?_
  · intro A h
    obtain ⟨ha,hc⟩ := mem_family.mp h
    obtain ⟨k,hk,hp⟩ := smaller_split hc
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    apply mem_union.mpr
    by_cases he : k = 2
    · subst k
      exact Or.inl (mem_family.mpr ⟨ha,hp⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨by omega,h2⟩,mem_family.mpr ⟨ha,hp⟩⟩)
  · exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)

theorem quadratic_upper (n : ℕ) (hn : 2 ≤ n+1) (b : Body) (T : ℝ) :
    reducibleCount (n+1) b T - eigenvalueCount (n+1) b T ≤
    patternCount (n+1) ![2,n+1-2] b T false +
    (∑ k ∈ Icc 3 ((n+1)/2), splitDegreeCount (n+1) k (n+1-k) b T) +
    ∑ m ∈ Icc 2 ((n+1)/2), (defectCount n m b T + cyclicCount n m b T) :=
  (remainder_le n hn b T).trans (Nat.add_le_add_right (split_le_quadratic _ _ _) _)

end Matrices
