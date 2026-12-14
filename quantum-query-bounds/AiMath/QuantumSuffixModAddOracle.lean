module

public import AiMath.QuantumQueryBackendDynamics
public import AiMath.QuantumAGZReadoutPhysical

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open PaperLib.QueryComplexity Cslib.Quantum

/-- The suffix simulator stores the complete old basis label and adds a clean
answer bit. Inactive indices use a fixed, known anchor. -/
noncomputable def suffixModEmbedding {n m : ℕ} (anchor : Fin n) :
    QueryWorkspace n m ↪ (Fin n×ZMod 2×QueryWorkspace n m) where
  toFun p:= (p.2.1.getD anchor,0,p)
  inj':=by intro p q h; exact congrArg (fun z=>z.2.2) h

@[simp] theorem suffixModEmbedding_apply {n m : ℕ} (anchor : Fin n)
    (p : QueryWorkspace n m) :
    suffixModEmbedding anchor p=(p.2.1.getD anchor,0,p) := rfl

/-- A fixed reversible gate, controlled by the clean answer bit. -/
def suffixStoredControl {n m : ℕ} : Equiv.Perm (Fin n×ZMod 2×QueryWorkspace n m) :=
  Function.Involutive.toPerm (fun p=>
    (p.1,p.2.1,bitOraclePermutation (fun _=>decide (p.2.1=1)) p.2.2)) (by
      intro p
      rcases p with ⟨i,z,w⟩
      change (i,z,bitOraclePermutation _ (bitOraclePermutation _ w))=(i,z,w)
      rw [agz_bitOracle_involutive])

noncomputable def suffixStoredUnitary {n m : ℕ} :
    ValueState (Fin n) (ZMod 2) (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      ValueState (Fin n) (ZMod 2) (QueryWorkspace n m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ suffixStoredControl

/-- The actual modular-addition permutation for answer modulus two. -/
def suffixModPermutation {n : ℕ} (W : Type*) (x : Cube n) :
    Equiv.Perm (Fin n×ZMod 2×W) :=
  Function.Involutive.toPerm
    (fun p=>(p.1,p.2.1+(if x p.1 then (1:ZMod 2) else 0),p.2.2)) (by
      intro p
      rcases p with ⟨i,z,w⟩
      have h11 : (1:ZMod 2)+1=0 := by decide
      cases hx : x i <;> simp [hx,add_assoc,h11])

 theorem suffixModOracle_eq_permutation {n : ℕ} (W : Type*) [Fintype W] (x : Cube n) :
    modAddOracle (W:=W) 2 x=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (suffixModPermutation W x) := by
  ext ψ p
  rcases p with ⟨i,z,w⟩
  rw [modAddOracle_apply]
  change ψ.ofLp (i,z-(if x i then (1:ZMod 2) else 0),w)=
    ψ.ofLp (i,z+(if x i then (1:ZMod 2) else 0),w)
  have hneg : -(1:ZMod 2)=1 := by decide
  cases hx : x i <;> simp [hx,sub_eq_add_neg,hneg]

/-- Compute, fixed controlled flip, uncompute. The query count is two on
EVERY branch, including inactive original indices and failed suffix attempts. -/
theorem suffixMod_two_query_basis {n m : ℕ} (anchor : Fin n) (x : Cube n)
    (p : QueryWorkspace n m) :
    suffixModPermutation (QueryWorkspace n m) x
      (suffixStoredControl
        (suffixModPermutation (QueryWorkspace n m) x (suffixModEmbedding anchor p)))=
      suffixModEmbedding anchor (bitOraclePermutation x p) := by
  have h11 : (1:ZMod 2)+1=0 := by decide
  rcases p with ⟨a,index,b⟩
  cases index with
  | none =>
    cases hx : x anchor <;> cases b <;>
      simp [suffixModPermutation,suffixStoredControl,suffixModEmbedding_apply,
        bitOraclePermutation,Function.Involutive.toPerm,hx,h11]
  | some i =>
    cases hx : x i <;> cases b <;>
      simp [suffixModPermutation,suffixStoredControl,suffixModEmbedding_apply,
        bitOraclePermutation,Function.Involutive.toPerm,hx,h11]

#print axioms suffixModOracle_eq_permutation
#print axioms suffixMod_two_query_basis
end AiMath.Quantum
