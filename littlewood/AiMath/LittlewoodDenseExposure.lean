module

public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators
/-- A reveal process with b equally likely choices at each step. The list
records the permitted numbers of passing choices, including exceptional steps. -/
inductive BoundedExposure (b : ℕ) : List ℕ → Type
  | leaf (accepted : Bool) : BoundedExposure b []
  | node {c : ℕ} {cs : List ℕ} (passes : Finset (Fin b))
      (children : Fin b → BoundedExposure b cs) : BoundedExposure b (c::cs)

def BoundedValid {b : ℕ} : {cs : List ℕ} → BoundedExposure b cs → Prop
  | _, .leaf _ => True
  | c::_, .node ps ch => ps.card ≤ c ∧ ∀ i, BoundedValid (ch i)

def acceptedCount {b : ℕ} : {cs : List ℕ} → BoundedExposure b cs → ℕ
  | _, .leaf a => if a then 1 else 0
  | _, .node ps ch => ∑ i ∈ ps, acceptedCount (ch i)

/-- Adaptive tests multiply their per-step cardinal bounds without any
independence assumption on the test outcomes. -/
theorem bounded_exposure_count {b : ℕ} {cs : List ℕ}
    (t : BoundedExposure b cs) (ht : BoundedValid t) :
    acceptedCount t ≤ cs.prod := by
  induction t with
  | leaf a => cases a <;> simp [acceptedCount]
  | @node c cs ps ch ih =>
    obtain ⟨hc, hch⟩ := ht
    simp only [acceptedCount, List.prod_cons]
    calc
      _ ≤ ∑ i ∈ ps, cs.prod := Finset.sum_le_sum (fun i _ => ih i (hch i))
      _ = ps.card * cs.prod := by simp
      _ ≤ c * cs.prod := Nat.mul_le_mul_right _ hc

/-- m nonexceptional steps with four fresh bits and maximum atom 3/4. -/
theorem dense_exposure_count (m : ℕ)
    (t : BoundedExposure 16 (List.replicate m 12)) (ht : BoundedValid t) :
    acceptedCount t ≤ 12^m := by
  simpa using bounded_exposure_count t ht
#print axioms bounded_exposure_count
#print axioms dense_exposure_count
end AiMath.Littlewood
