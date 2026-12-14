module

public import AiMath.QuantumAEBitOracle
public import AiMath.QuantumSuffixReadout

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Papers.arxiv_2608_00741

noncomputable def aeSlice {S W : Type*} (m : OracleMode) (w : W)
    (ψ : EuclideanSpace ℂ (S×OracleMode×W)) : EuclideanSpace ℂ S :=
  WithLp.toLp 2 fun s=>ψ.ofLp (s,m,w)

/-- Apply a known unitary on S, identically in all three oracle modes. -/
noncomputable def aeKnownUnitary {S W : Type*} [Fintype S] [Fintype W]
    (H : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    EuclideanSpace ℂ (S×OracleMode×W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S×OracleMode×W) :=
  let e : (S×OracleMode×W)≃((OracleMode×W)×S) :=
    {toFun:=fun p=>(p.2,p.1),invFun:=fun p=>(p.2,p.1),
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  (reindexUnitary e).trans
    ((ctrlUnitary (fun _ : OracleMode×W=>H)).trans (reindexUnitary e.symm))

 theorem aeSlice_known {S W : Type*} [Fintype S] [Fintype W]
    (H : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (m : OracleMode) (w : W) (ψ : EuclideanSpace ℂ (S×OracleMode×W)) :
    aeSlice m w (aeKnownUnitary H ψ)=H (aeSlice m w ψ) := by
  ext s
  rfl

 theorem aeSlice_oracle {S W : Type*} [Fintype S] [Fintype W]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (m : OracleMode) (w : W) (ψ : EuclideanSpace ℂ (S×OracleMode×W)) :
    aeSlice m w (oracleCall U ψ)=
      (match m with
       | .id=>aeSlice m w ψ
       | .fwd=>U (aeSlice m w ψ)
       | .inv=>U.symm (aeSlice m w ψ)) := by
  ext s
  cases m <;> rfl

/-- Known conjugation costs no unknown-input queries, including in the
inactive mode. Forward and inverse calls are both handled exactly. -/
theorem ae_oracleCall_conjugate {S W : Type*} [Fintype S] [Fintype W]
    (H U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    oracleCall (W:=W) ((H.trans U).trans H.symm)=
      ((aeKnownUnitary H).trans (oracleCall U)).trans (aeKnownUnitary H.symm) := by
  ext ψ p
  rcases p with ⟨s,m,w⟩
  change (aeSlice m w (oracleCall ((H.trans U).trans H.symm) ψ)).ofLp s=
    (aeSlice m w (aeKnownUnitary H.symm (oracleCall U (aeKnownUnitary H ψ)))).ofLp s
  rw [aeSlice_oracle,aeSlice_known,aeSlice_oracle,aeSlice_known]
  cases m with
  | id => simp only [LinearIsometryEquiv.symm_apply_apply]
  | fwd => rfl
  | inv => rfl

/-- A controlled QAE call to the unconjugated standard bit oracle becomes one
canonical query on the embedded state. All mode branches are included. -/
theorem ae_bit_oracle_embed {n : ℕ} (W : Type*) [Fintype W] (x : Cube n)
    (ψ : EuclideanSpace ℂ ((Fin n×Bool)×OracleMode×W)) :
    suffixBitUnitary x
      (AiMath.QuantumAGZCompat.extendByZero (countOracleEmbedding W) ψ)=
      AiMath.QuantumAGZCompat.extendByZero (countOracleEmbedding W)
        (oracleCall (countBitUnitary x) ψ) := by
  rw [oracleCall_countBitUnitary]
  exact suffix_extend_permutation (countOracleEmbedding W) (countControlledPermutation W x)
    (bitOraclePermutation x) (countOracleEmbedding_permutation W x) ψ

#print axioms ae_oracleCall_conjugate
#print axioms ae_bit_oracle_embed
end AiMath.Quantum
