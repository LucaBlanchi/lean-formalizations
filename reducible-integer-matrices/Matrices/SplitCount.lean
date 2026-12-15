module

public import Matrices.DefectBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices
open Polynomial Finset
noncomputable section

def HasSplit (k l : ℕ) (p : ℚ[X]) : Prop :=
  ∃ u v : ℚ[X], u.Monic ∧ v.Monic ∧ IsCoprime u v ∧
    u.natDegree = k ∧ v.natDegree = l ∧ p = u*v

def splitDegreeCount (n k l : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => HasSplit k l A.charpoly)).card

theorem split_le_sum (n : ℕ) (b : Body) (T : ℝ) :
    splitCount n b T ≤ ∑ k ∈ Icc 2 (n-2), splitDegreeCount n k (n-k) b T := by
  classical
  unfold splitCount splitDegreeCount
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro A h
  obtain ⟨hb,u,v,hu,hv,hc,ku,kv,eq⟩ := mem_family.mp h
  have hn : n = u.natDegree + v.natDegree := by
    have e := Matrix.charpoly_natDegree_eq_dim A
    rw [eq, natDegree_mul hu.ne_zero hv.ne_zero, Fintype.card_fin] at e
    exact e.symm
  refine mem_biUnion.mpr ⟨u.natDegree, mem_Icc.mpr ⟨ku, by omega⟩, ?_⟩
  exact mem_family.mpr ⟨hb,u,v,hu,hv,hc,rfl,by omega,eq⟩

theorem defect_le_sum (n m : ℕ) (b : Body) (T : ℝ) :
    defectCount n m b T * ⌊T⌋.toNat ≤
    ∑ k ∈ Icc 2 (n+1-2), splitDegreeCount (n+1) k (n+1-k) b (2*T) :=
  (defect_le_split n m b T).trans (split_le_sum _ _ _)

theorem split_product_lower {n k : ℕ} (h : k ∈ Icc 2 (n-2)) :
    2*(n-2) ≤ k*(n-k) := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp h
  have ht : 2 ≤ n-k := by omega
  have he : n-2 + 2 = k + (n-k) := by omega
  nlinarith [Nat.mul_le_mul ha ht]

end
end Matrices
