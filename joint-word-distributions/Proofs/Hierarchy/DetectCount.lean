module
public import Proofs.Hierarchy.DetectMatrix
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Matrix Module
abbrev Inputs (K : Type) (n : ℕ) := Bits n × (Fin (n+1) → K) × (Fin (n+1) → K)

omit [Fintype K] [CharP K 2] in
def uncurryBox (a : K) (n : ℕ) : Inputs K n ≃ (Fin (n+1) → Box a) where
  toFun p i := ⟨p.2.1 i,p.2.2 i,p.1 i⟩
  invFun x := (fun i => (x i).s,fun i => (x i).x,fun i => (x i).z)
  left_inv _ := rfl
  right_inv _ := rfl

def score (C : Mat n) (a : K) (t : Bits n) : ℝ :=
  Fintype.card K ^ (finrank K (LinearMap.ker (testMatrix C t a).mulVecLin))

theorem compute_prob (C : Mat n) (a : K) :
    prob (Box a) (relators C) = (∑ t, score C a t) * (Fintype.card K : ℝ)^(n+1) /
      Nat.card (Inputs K n) := by
  let f (z : Inputs K n) : ℝ :=
    if z.2.1 ∈ LinearMap.ker (testMatrix C z.1 a).mulVecLin then 1 else 0
  have eq : prob (Box a) (relators C) = avg f := by
    symm
    apply avg_equiv (uncurryBox a n)
    intro z
    unfold f δ
    split <;> split <;> try rfl
    all_goals have e := test_iff C (uncurryBox a n z); simp only [uncurryBox,Equiv.coe_fn_mk] at e;tauto
  rw [eq,avg_sum,Fintype.sum_prod_type,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type]
  let V := LinearMap.ker (testMatrix C t a).mulVecLin
  have h : (∑ x : Fin (n+1) → K, if x ∈ V then (1:ℝ) else 0) = score C a t := by
    rw [Finset.sum_boole,← Fintype.card_subtype,Module.card_eq_pow_finrank (K := K) (V := V)]
    simp [score,V]
  rw [← h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp [f,V,mul_comm]
  split <;> simp

end TwoProfiles
