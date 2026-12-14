module

public import AiMath.QuantumQueryPhysical
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace AiMath.Quantum

noncomputable def agzAnswerEquiv : ZMod 2≃Bool :=
  (ZMod.finEquiv 2).toEquiv.symm.trans finTwoEquiv

 theorem agzAnswerEquiv_sub (b : ZMod 2) (t : Bool) :
    agzAnswerEquiv (b-(if t then 1 else 0))=xor (agzAnswerEquiv b) t := by
  fin_cases b <;> cases t <;> decide

/-- Embed the standard modular-two oracle workspace into our canonical
workspace; unused coordinates include the inactive query register. -/
noncomputable def agzWorkspaceEmbedding (n : ℕ) (W : Type*) [Fintype W] :
    (Fin n×ZMod 2×W)↪QueryWorkspace n (Fintype.card W+1) where
  toFun p := (Fin.castSucc (Fintype.equivFin W p.2.2),(some p.1,agzAnswerEquiv p.2.1))
  inj' := by
    intro p q hpq
    obtain ⟨pi,pb,pw⟩ := p
    obtain ⟨qi,qb,qw⟩ := q
    have hw := congrArg Prod.fst hpq
    have hi := congrArg (fun j=>j.2.1) hpq
    have hb := congrArg (fun j=>j.2.2) hpq
    have hwe : pw=qw := (Fintype.equivFin W).injective (Fin.castSucc_inj.mp hw)
    have hie : pi=qi := Option.some.inj hi
    have hbe : pb=qb := agzAnswerEquiv.injective hb
    exact Prod.ext hie (Prod.ext hbe hwe)

/-- The two query permutations agree under the explicit embedding, so
conversion preserves the number of oracle calls exactly. -/
theorem agzWorkspaceEmbedding_oracle {n : ℕ} (W : Type*) [Fintype W]
    (x : Cube n) (p : Fin n×ZMod 2×W) :
    bitOraclePermutation x (agzWorkspaceEmbedding n W p)=
      agzWorkspaceEmbedding n W (p.1,p.2.1-(if x p.1 then 1 else 0),p.2.2) := by
  obtain ⟨i,b,w⟩ := p
  change ((Fintype.equivFin W w).castSucc,some i,xor (agzAnswerEquiv b) (x i))=
    ((Fintype.equivFin W w).castSucc,some i,agzAnswerEquiv (b-(if x i then 1 else 0)))
  rw [agzAnswerEquiv_sub]

#print axioms agzWorkspaceEmbedding_oracle
end AiMath.Quantum
