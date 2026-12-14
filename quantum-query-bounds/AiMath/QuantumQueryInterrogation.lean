module

public import AiMath.QuantumQuery

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- The inactive query has phase one. -/
def optionPhase {n : ℕ} (i : Option (Fin n)) (x : Cube n) : ℝ :=
  match i with | none => 1 | some j => bitSign (x j)

/-- A concrete query schedule: enumerate a subset once, then use inactive queries. -/
noncomputable def subsetSchedule {n : ℕ} (S : Finset (Fin n)) (r : ℕ) : Option (Fin n) :=
  S.toList[r]?

 theorem list_phase_product {n : ℕ} (q : ℕ) (l : List (Fin n)) (hl : l.length ≤ q)
    (x : Cube n) :
    (∏ r ∈ Finset.range q, optionPhase l[r]? x) = (l.map (fun i => bitSign (x i))).prod := by
  induction q generalizing l with
  | zero =>
    have he : l=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [he]
  | succ q ih =>
    cases l with
    | nil => simp [optionPhase]
    | cons i l =>
      rw [Finset.prod_range_succ']
      simpa only [List.getElem?_cons_zero,List.getElem?_cons_succ,optionPhase,
        List.map_cons,List.prod_cons,mul_comm] using congrArg (fun t => bitSign (x i)*t)
          (ih l (by simpa using Nat.le_of_succ_le_succ hl))

 theorem walsh_eq_prod {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh S x = ∏ i ∈ S, bitSign (x i) := by
  exact Finset.prod_ite_mem_eq S (fun i => bitSign (x i))

/-- Every retained character is realized with q queries and explicit inactive padding. -/
theorem subsetSchedule_phase {n q : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ q)
    (x : Cube n) :
    (∏ r ∈ Finset.range q, optionPhase (subsetSchedule S r) x) = walsh S x := by
  calc
    _ = (S.toList.map (fun i => bitSign (x i))).prod := by
      exact list_phase_product q S.toList (by simpa using hS) x
    _ = ∏ i ∈ S, bitSign (x i) := Finset.prod_map_toList S _
    _ = walsh S x := (walsh_eq_prod S x).symm

/-- Amplitudes after r actual diagonal oracle calls. -/
noncomputable def interrogationPrefix {n : ℕ} (v : Finset (Fin n) → ℂ) (r : ℕ)
    (x : Cube n) (S : Finset (Fin n)) : ℂ :=
  (∏ k ∈ Finset.range r, (optionPhase (subsetSchedule S k) x : ℂ)) * v S

 theorem interrogationPrefix_circuit {n : ℕ} (v : Finset (Fin n) → ℂ) (r : ℕ) :
    PhaseCircuit n (Finset (Fin n)) r (interrogationPrefix v r) := by
  induction r with
  | zero =>
    have he : interrogationPrefix v 0 = (fun _ : Cube n => v) := by
      funext x S; simp [interrogationPrefix]
    rw [he]
    exact PhaseCircuit.initial v
  | succ r ih =>
    have hh := PhaseCircuit.query (fun S => subsetSchedule S r) ih
    have he : queryState (fun S => subsetSchedule S r) (interrogationPrefix v r) =
        interrogationPrefix v (r+1) := by
      funext x S
      simp only [interrogationPrefix,Finset.prod_range_succ,queryState]
      cases hs : subsetSchedule S r <;> simp [hs,optionPhase] <;> ring
    rwa [he] at hh

/-- For any state supported on retained subsets, the actual q-query output
has precisely the Walsh phases claimed by interrogation. -/
theorem interrogationPrefix_final {n q : ℕ} (v : Finset (Fin n) → ℂ)
    (hv : ∀ S, q < S.card → v S=0) (x : Cube n) (S : Finset (Fin n)) :
    interrogationPrefix v q x S = (walsh S x : ℂ)*v S := by
  by_cases hS : S.card ≤ q
  · have hh := subsetSchedule_phase S hS x
    simp only [interrogationPrefix]
    rw [← Complex.ofReal_prod,hh]
  · simp [interrogationPrefix,hv S (Nat.lt_of_not_ge hS)]

#print axioms interrogationPrefix_circuit
#print axioms interrogationPrefix_final
end AiMath.Quantum
