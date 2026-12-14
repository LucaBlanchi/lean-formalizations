module

public import AiMath.QuantumQueryBit
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- Canonical finite workspace: ancillary register, query index (including
inactive), and one answer bit. -/
abbrev QueryWorkspace (n m : ℕ) := Fin m × (Option (Fin n) × Bool)

def canonicalIndex {n m : ℕ} (j : QueryWorkspace n m) : Option (Fin n) := j.2.1

def canonicalFlip {n m : ℕ} (j : QueryWorkspace n m) : QueryWorkspace n m :=
  (j.1,j.2.1,!j.2.2)

/-- Input-dependent permutation implemented by the standard bit oracle. -/
def bitOraclePermutation {n m : ℕ} (x : Cube n) : QueryWorkspace n m ≃ QueryWorkspace n m :=
  Function.Involutive.toPerm (fun j =>
    match j.2.1 with
    | none => j
    | some i => (j.1,j.2.1,xor j.2.2 (x i))) (by
      intro j
      obtain ⟨a,index,b⟩ := j
      cases index with
      | none => rfl
      | some i => cases b <;> cases hx : x i <;> simp [hx])

 theorem canonical_query_permutation {n m : ℕ}
    (ψ : Cube n → QueryWorkspace n m → ℂ) (x : Cube n) (j : QueryWorkspace n m) :
    bitQueryState canonicalIndex canonicalFlip ψ x j = ψ x (bitOraclePermutation x j) := by
  obtain ⟨a,index,b⟩ := j
  cases index with
  | none => rfl
  | some i => cases b <;> cases hx : x i <;>
    simp [bitQueryState,canonicalIndex,canonicalFlip,bitOraclePermutation,Function.Involutive.toPerm,hx]

 theorem canonical_query_normSq {n m : ℕ}
    (ψ : Cube n → QueryWorkspace n m → ℂ) (x : Cube n) :
    (∑ j, Complex.normSq (bitQueryState canonicalIndex canonicalFlip ψ x j)) =
      ∑ j, Complex.normSq (ψ x j) := by
  simp only [canonical_query_permutation]
  exact Equiv.sum_comp (bitOraclePermutation x) (fun j => Complex.normSq (ψ x j))

/-- Actual unitary matrices preserve the total Born mass. -/
theorem unitary_normSq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ ℂ) (hU : Uᴴ*U=1) (v : κ → ℂ) :
    (∑ j, Complex.normSq ((U *ᵥ v) j)) = ∑ j, Complex.normSq (v j) := by
  have hh : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  apply Complex.ofReal_injective
  simpa [dotProduct,Complex.normSq_eq_conj_mul_self] using hh

/-- Physical bit circuits impose normalization and unitarity at each stage.
The broader `BitCircuit` is used only through the forgetful theorem below. -/
inductive PhysicalBitCircuit (n m : ℕ) :
    ℕ → (Cube n → QueryWorkspace n m → ℂ) → Prop
  | initial (v : QueryWorkspace n m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1) :
      PhysicalBitCircuit n m 0 (fun _ => v)
  | mix {q : ℕ} {ψ : Cube n → QueryWorkspace n m → ℂ}
      (U : Matrix (QueryWorkspace n m) (QueryWorkspace n m) ℂ) (hU : Uᴴ*U=1)
      (h : PhysicalBitCircuit n m q ψ) : PhysicalBitCircuit n m q (mixState U ψ)
  | query {q : ℕ} {ψ : Cube n → QueryWorkspace n m → ℂ}
      (h : PhysicalBitCircuit n m q ψ) :
      PhysicalBitCircuit n m (q+1) (bitQueryState canonicalIndex canonicalFlip ψ)

 theorem PhysicalBitCircuit.toBitCircuit {n m q : ℕ}
    {ψ : Cube n → QueryWorkspace n m → ℂ} (h : PhysicalBitCircuit n m q ψ) :
    BitCircuit n (QueryWorkspace n m) q ψ := by
  induction h with
  | initial v hv => exact BitCircuit.initial v
  | mix U hU h ih => exact BitCircuit.mix U ih
  | query h ih => exact BitCircuit.query canonicalIndex canonicalFlip ih

 theorem PhysicalBitCircuit.normalized {n m q : ℕ}
    {ψ : Cube n → QueryWorkspace n m → ℂ} (h : PhysicalBitCircuit n m q ψ)
    (x : Cube n) : (∑ j,Complex.normSq (ψ x j))=1 := by
  induction h with
  | initial v hv => exact hv
  | mix U hU h ih =>
    simpa only [mixState,Matrix.mulVec,dotProduct] using
      (unitary_normSq_sum U hU _).trans ih
  | query h ih => rw [canonical_query_normSq]; exact ih

 theorem PhysicalBitCircuit.lowDegree {n m q : ℕ}
    {ψ : Cube n → QueryWorkspace n m → ℂ} (h : PhysicalBitCircuit n m q ψ) :
    LowDegreeState q ψ := h.toBitCircuit.lowDegree

/-- A valid two-output instrument. Completeness is an exact Gram identity;
every such pair defines a physical two-outcome POVM. The converse square-root
representation of arbitrary POVMs is a separate theorem, not an assumption
hidden in the query-degree theorem. -/
structure BinaryInstrument (κ : Type*) [Fintype κ] [DecidableEq κ] where
  zero : Matrix κ κ ℂ
  one : Matrix κ κ ℂ
  complete : zeroᴴ*zero + oneᴴ*one = 1

#print axioms PhysicalBitCircuit.normalized
#print axioms PhysicalBitCircuit.lowDegree
end AiMath.Quantum
