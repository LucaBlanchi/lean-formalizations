module

public import AiMath.QuantumQueryInterrogation
public import AiMath.QuantumCubeBasis

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff

/-- Frequency contributed by a single active or inactive phase query. -/
def optionFrequency {n : ℕ} (i : Option (Fin n)) : Finset (Fin n) :=
  Option.casesOn (motive := fun _ => Finset (Fin n)) i ∅ (fun j => {j})

/-- The XOR of queried coordinates, retaining precisely odd multiplicities. -/
def parityFrequency {n : ℕ} : List (Option (Fin n)) → Finset (Fin n)
  | [] => ∅
  | i::l => optionFrequency i ∆ parityFrequency l

 theorem optionPhase_frequency {n : ℕ} (i : Option (Fin n)) (x : Cube n) :
    optionPhase i x = walsh (optionFrequency i) x := by
  cases i <;> simp [optionPhase,optionFrequency]

 theorem parityFrequency_phase {n : ℕ} (l : List (Option (Fin n))) (x : Cube n) :
    (l.map (fun i => optionPhase i x)).prod = walsh (parityFrequency l) x := by
  induction l with
  | nil => simp [parityFrequency]
  | cons i l ih =>
    simp only [parityFrequency,List.map_cons,List.prod_cons,walsh_mul]
    rw [ih,optionPhase_frequency]

 theorem parityFrequency_card_le {n : ℕ} (l : List (Option (Fin n))) :
    (parityFrequency l).card ≤ l.length := by
  induction l with
  | nil => simp [parityFrequency]
  | cons i l ih =>
    cases i with
    | none => simpa [parityFrequency,optionFrequency,Finset.symmDiff_def] using ih.trans (Nat.le_succ l.length)
    | some i =>
      simp only [parityFrequency,optionFrequency,List.length_cons]
      calc
        ({i} ∆ parityFrequency l).card ≤ ({i} ∪ parityFrequency l).card :=
          Finset.card_le_card Finset.symmDiff_subset_union
        _ ≤ ({i} : Finset (Fin n)).card+(parityFrequency l).card := Finset.card_union_le _ _
        _ ≤ l.length+1 := by simpa [Nat.add_comm] using Nat.add_le_add_left ih 1

/-- The phase-basis answer bit decides whether a queried input bit is active. -/
def activeBatchIndex {n q : ℕ} (index : Fin q → Option (Fin n)) (answer : Cube q)
    (r : Fin q) : Option (Fin n) := if answer r then index r else none

def batchFrequency {n q : ℕ} (index : Fin q → Option (Fin n)) (answer : Cube q) : Finset (Fin n) :=
  parityFrequency (List.ofFn (activeBatchIndex index answer))

 theorem batchFrequency_card_le {n q : ℕ} (index : Fin q → Option (Fin n)) (answer : Cube q) :
    (batchFrequency index answer).card ≤ q := by
  simpa [batchFrequency] using parityFrequency_card_le (List.ofFn (activeBatchIndex index answer))

 theorem batchPhase_eq_walsh {n q : ℕ} (index : Fin q → Option (Fin n))
    (answer : Cube q) (x : Cube n) :
    (∏ r : Fin q,optionPhase (activeBatchIndex index answer r) x) =
      walsh (batchFrequency index answer) x := by
  simpa [batchFrequency,List.map_ofFn,List.prod_ofFn] using
    parityFrequency_phase (List.ofFn (activeBatchIndex index answer)) x

/-- Disjoint frequency classes give the actual orthogonal coefficient vectors
of an arbitrary initial state in the phase-query basis. -/
def batchCoefficient {Ω : Type*} {n q : ℕ}
    (index : Ω → Fin q → Option (Fin n)) (answer : Ω → Cube q) (v : Ω → ℂ)
    (S : Finset (Fin n)) (j : Ω) : ℂ :=
  if batchFrequency (index j) (answer j)=S then v j else 0

 theorem batchCoefficient_orthogonal {Ω : Type*} [Fintype Ω] {n q : ℕ}
    (index : Ω → Fin q → Option (Fin n)) (answer : Ω → Cube q) (v : Ω → ℂ)
    (S T : Finset (Fin n)) (hST : S≠T) :
    (∑ j,star (batchCoefficient index answer v S j)*batchCoefficient index answer v T j)=0 := by
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hs : batchFrequency (index j) (answer j)=S
  · have ht : batchFrequency (index j) (answer j)≠T := fun ht => hST (hs.symm.trans ht)
    simp [batchCoefficient,hs,ht,hST]
  · simp [batchCoefficient,hs]

#print axioms batchPhase_eq_walsh
#print axioms batchCoefficient_orthogonal
end AiMath.Quantum
