module
public import Proofs.Hierarchy.RankDrop
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Matrix Module

theorem score_eq (C : Mat n) (a : K) (t : Bits n) :
    score C a t = (Fintype.card K:ℝ)^(n+1-(testMatrix C t a).rank) := by
  have hh := (testMatrix C t a).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at hh
  unfold score Matrix.rank
  congr 1
  omega

theorem detected (C : Mat n) (v : Fin n → K) (hv : v ≠ 0)
    (e : ∀ j, (∑ i, (C i j) • v i) = a * v j)
    (hb : n < (minpoly F b).natDegree) :
    prob (Box b) (relators C) < prob (Box a) (relators C) := by
  rw [compute_prob,compute_prob]
  apply div_lt_div_of_pos_right _ (by exact_mod_cast Nat.card_pos)
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have ht : 1 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.one_lt_card
  apply Finset.sum_lt_sum
  · intro t _
    rw [score_eq,score_eq]
    exact pow_le_pow_right₀ ht.le (Nat.sub_le_sub_left
      (generic_le (commPart C t) (squarePart C) a b (by simpa)) _)
  refine ⟨markedBit n,Finset.mem_univ _,?_⟩
  rw [score_eq,score_eq,full_rank C hb]
  exact pow_lt_pow_right₀ ht (by have := drops C v hv e;omega)

end TwoProfiles
