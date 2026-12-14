module

public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Lean.Elab.Tactic.Omega
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Input-independent finite matchings with one canonical orientation for
 each unordered edge. No graph-walk or quantum-algorithm premise is used. -/
namespace AiMath.Quantum.Hamming
open scoped BigOperators

abbrev Edge (n : ℕ) := {p : Fin n×Fin n // p.1<p.2}

def endpoints {n : ℕ} (e : Edge n) : Finset (Fin n) :={e.val.1,e.val.2}

@[simp] theorem endpoints_card {n : ℕ} (e : Edge n) : (endpoints e).card=2 := by
  exact Finset.card_pair e.property.ne

abbrev Matching (n : ℕ) :=
  {M : Finset (Edge n) // (M : Set (Edge n)).PairwiseDisjoint endpoints}

abbrev Layer (n j : ℕ) := {M : Matching n // M.val.card=j}

def support {n : ℕ} (M : Matching n) : Finset (Fin n) :=M.val.biUnion endpoints

def residual {n : ℕ} (M : Matching n) : Finset (Fin n) :=Finset.univ\support M

@[simp] theorem mem_support {n : ℕ} (M : Matching n) (i : Fin n) :
    i∈support M↔∃e∈M.val,i∈endpoints e := by simp [support]

 theorem endpoints_subset_support {n : ℕ} (M : Matching n) (e : Edge n) (he : e∈M.val) :
    endpoints e⊆support M := by
  intro i hi
  exact (mem_support M i).mpr ⟨e,he,hi⟩

 theorem support_card {n : ℕ} (M : Matching n) : (support M).card=2*M.val.card := by
  rw [support,Finset.card_biUnion M.property]
  simp [Nat.mul_comm]

 theorem twice_size_le {n : ℕ} (M : Matching n) : 2*M.val.card≤n := by
  have h:=Finset.card_le_card (Finset.subset_univ (support M))
  simpa only [support_card,Finset.card_univ,Fintype.card_fin] using h

 theorem residual_card {n : ℕ} (M : Matching n) : (residual M).card=n-2*M.val.card := by
  rw [residual,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ,Fintype.card_fin,support_card]

 theorem layer_residual_card {n j : ℕ} (M : Layer n j) : (residual M.val).card=n-2*j := by
  rw [residual_card,M.property]

/-- Edge signs are stored once, using the canonical increasing orientation. -/
def weight {n : ℕ} (z : Fin n→ℝ) (M : Matching n) : ℝ :=
  ∏e∈M.val,(z e.val.1-z e.val.2)

def sign {n : ℕ} (x : Fin n→Bool) (i : Fin n) : ℝ :=if x i then -1 else 1

def hWeight {n : ℕ} (x : Fin n→Bool) (M : Matching n) : ℝ :=weight (sign x) M

end AiMath.Quantum.Hamming
