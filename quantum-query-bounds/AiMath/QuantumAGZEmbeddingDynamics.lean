module

public import AiMath.QuantumAGZWorkspaceEmbedding
public import AiMath.QuantumAGZUnitaryMatrix
public import AiMath.QuantumAGZExtendByZero
public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.ExactQuantumQuery

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix Cslib Cslib.Quantum PaperLib.QueryComplexity

 theorem agz_extend_apply_emb {A P : Type*} [Fintype A] [Fintype P]
    (j : A↪P) (ψ : EuclideanSpace ℂ A) (a : A) :
    (AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp (j a)=ψ.ofLp a := by
  change Function.extend j ψ.ofLp 0 (j a)=ψ.ofLp a
  exact j.injective.extend_apply ψ.ofLp 0 a

/-- The extension is an actual unitary, identical on unused basis states. -/
theorem agz_directSumUnitary_extend {A P : Type*} [Fintype A] [Fintype P]
    (j : A↪P) (U : EuclideanSpace ℂ A≃ₗᵢ[ℂ]EuclideanSpace ℂ A)
    (ψ : EuclideanSpace ℂ A) :
    directSumUnitary j U (AiMath.QuantumAGZCompat.extendByZero j ψ)=
      AiMath.QuantumAGZCompat.extendByZero j (U ψ) := by
  classical
  ext p
  by_cases hp : p∈Set.range j
  · obtain ⟨a,rfl⟩ := hp
    rw [directSumUnitary_apply_emb,agz_extend_apply_emb]
    have he : (WithLp.toLp 2 fun a'=>
        (AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp (j a'))=ψ := by
      ext a'; exact agz_extend_apply_emb j ψ a'
    rw [he]
  · rw [directSumUnitary_apply_of_not_mem _ _ _ hp,
      AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hp,
      AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hp]

 theorem agz_bitOracle_involutive {n m : ℕ} (x : Cube n) :
    Function.Involutive (bitOraclePermutation (m:=m) x) := by
  intro j
  obtain ⟨a,index,b⟩ := j
  cases index with
  | none => rfl
  | some i => cases b <;> cases hx : x i <;>
      simp [bitOraclePermutation,Function.Involutive.toPerm,hx]

/-- One modulus-two oracle step becomes exactly one canonical bit query. -/
theorem agz_embed_modAddOracle {n : ℕ} (W : Type*) [Fintype W]
    (ψ : Cube n→ValueState (Fin n) (ZMod 2) W) (x : Cube n) :
    bitQueryState canonicalIndex canonicalFlip
      (fun x=>(AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W) (ψ x)).ofLp) x=
      (AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W)
        (modAddOracle 2 x (ψ x))).ofLp := by
  classical
  ext j
  rw [canonical_query_permutation]
  by_cases hj : j∈Set.range (agzWorkspaceEmbedding n W)
  · obtain ⟨p,rfl⟩ := hj
    rw [agzWorkspaceEmbedding_oracle,agz_extend_apply_emb,agz_extend_apply_emb,modAddOracle_apply]
  · have hnot : bitOraclePermutation x j∉Set.range (agzWorkspaceEmbedding n W) := by
      rintro ⟨p,hp⟩
      apply hj
      refine ⟨(p.1,p.2.1-(if x p.1 then 1 else 0),p.2.2),?_⟩
      rw [←agzWorkspaceEmbedding_oracle,hp,agz_bitOracle_involutive]
    rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hnot,
      AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hj]

#print axioms agz_directSumUnitary_extend
#print axioms agz_embed_modAddOracle
end AiMath.Quantum
