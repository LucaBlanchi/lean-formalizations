module

public import AiMath.QuantumAEVendor.Papers.arxiv_2608_00741.QuantumOracle
public import AiMath.QuantumAGZEmbeddingDynamics

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Papers.arxiv_2608_00741

/-- The counting input oracle itself is an involution. -/
def countBitPermutation {n : ℕ} (x : Cube n) : Equiv.Perm (Fin n×Bool) :=
  Function.Involutive.toPerm (fun p=>(p.1,xor p.2 (x p.1))) (by
    intro p
    rcases p with ⟨i,b⟩
    cases b <;> cases hx : x i <;> simp [hx])

noncomputable def countBitUnitary {n : ℕ} (x : Cube n) :
    EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (countBitPermutation x)

def countControlledPermutation {n : ℕ} (W : Type*) (x : Cube n) :
    Equiv.Perm ((Fin n×Bool)×OracleMode×W) :=
  Function.Involutive.toPerm (fun p=>
    match p.2.1 with
    | .id => p
    | .fwd => ((p.1.1,xor p.1.2 (x p.1.1)),p.2)
    | .inv => ((p.1.1,xor p.1.2 (x p.1.1)),p.2)) (by
      intro p
      rcases p with ⟨⟨i,b⟩,m,w⟩
      cases m <;> cases b <;> cases hx : x i <;> simp [hx])

/-- Both forward and inverse branches are literal single bit queries. -/
theorem oracleCall_countBitUnitary {n : ℕ} (W : Type*) [Fintype W] (x : Cube n) :
    oracleCall (W:=W) (countBitUnitary x)=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (countControlledPermutation W x) := by
  have hs : (countBitUnitary x).symm=countBitUnitary x := by
    change (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (countBitPermutation x)).symm=_
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  ext ψ p
  rcases p with ⟨⟨i,b⟩,m,w⟩
  cases m with
  | id => rfl
  | fwd => rfl
  | inv =>
    change ((countBitUnitary x).symm
      (WithLp.toLp 2 fun s=>ψ.ofLp (s,OracleMode.inv,w))).ofLp (i,b)=_
    rw [hs]
    rfl

abbrev CountOracleTag (n : ℕ) (W : Type*) := Fin n×OracleMode×W

noncomputable def countOracleEmbedding {n : ℕ} (W : Type*) [Fintype W] :
    ((Fin n×Bool)×OracleMode×W)↪
      QueryWorkspace n (Fintype.card (CountOracleTag n W)+1) where
  toFun p:=
    ((Fintype.equivFin (CountOracleTag n W) (p.1.1,p.2)).castSucc,
      ((match p.2.1 with | .id=>none | .fwd=>some p.1.1 | .inv=>some p.1.1),p.1.2))
  inj':=by
    intro p q h
    have ht := (Fintype.equivFin (CountOracleTag n W)).injective
      (Fin.castSucc_inj.mp (congrArg Prod.fst h))
    have hb := congrArg (fun z=>z.2.2) h
    rcases p with ⟨⟨i,b⟩,m,w⟩
    rcases q with ⟨⟨i',b'⟩,m',w'⟩
    have hi : i=i' := congrArg Prod.fst ht
    have hm : (m,w)=(m',w') := congrArg Prod.snd ht
    cases hi
    cases hb
    cases hm
    rfl

/-- Inactive modes retain their entire original tag; active modes query the
same input coordinate. This is a true basis injection, with no promise on mode. -/
theorem countOracleEmbedding_permutation {n : ℕ} (W : Type*) [Fintype W]
    (x : Cube n) (p : (Fin n×Bool)×OracleMode×W) :
    countOracleEmbedding W (countControlledPermutation W x p)=
      bitOraclePermutation x (countOracleEmbedding W p) := by
  rcases p with ⟨⟨i,b⟩,m,w⟩
  cases m <;> rfl

#print axioms oracleCall_countBitUnitary
#print axioms countOracleEmbedding_permutation
end AiMath.Quantum
