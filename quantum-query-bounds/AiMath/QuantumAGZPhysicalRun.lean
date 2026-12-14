module

public import AiMath.QuantumAGZEmbeddingDynamics

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix Cslib Cslib.Quantum PaperLib.QueryComplexity

noncomputable def agzLiftedUnitary {n : ℕ} {W : Type*} [Fintype W]
    (U : ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W) :
    Matrix (QueryWorkspace n (Fintype.card W+1)) (QueryWorkspace n (Fintype.card W+1)) ℂ :=
  euclideanUnitaryMatrix (directSumUnitary (agzWorkspaceEmbedding n W) U)

 theorem agzLiftedUnitary_unitary {n : ℕ} {W : Type*} [Fintype W]
    (U : ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W) :
    (agzLiftedUnitary U)ᴴ*agzLiftedUnitary U=1 :=
  euclideanUnitaryMatrix_unitary _

 theorem agz_mix_extended {n : ℕ} {W : Type*} [Fintype W]
    (U : ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W)
    (ψ : Cube n→ValueState (Fin n) (ZMod 2) W) :
    mixState (agzLiftedUnitary U)
      (fun x=>(AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W) (ψ x)).ofLp)=
      (fun x=>(AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W) (U (ψ x))).ofLp) := by
  funext x
  change euclideanUnitaryMatrix _*ᵥ_= _
  rw [euclideanUnitaryMatrix_action]
  change (directSumUnitary _ U (AiMath.QuantumAGZCompat.extendByZero _ (ψ x))).ofLp=_
  rw [agz_directSumUnitary_extend]

 theorem agz_extended_initial_mass {n : ℕ} {W : Type*} [Fintype W]
    (ψ : ValueState (Fin n) (ZMod 2) W) (hψ : ‖ψ‖=1) :
    (∑j,Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero
      (agzWorkspaceEmbedding n W) ψ).ofLp j))=1 := by
  calc
    _ = ‖AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W) ψ‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Complex.normSq_eq_norm_sq]
    _ = 1 := by rw [LinearIsometry.norm_map,hψ]; norm_num

/-- The upstream modulus-two execution is simulated by an actual physical
circuit with exactly the same number of standard bit-oracle calls. -/
theorem agz_runValue_physical {n : ℕ} (W : Type*) [Fintype W]
    (U : ℕ→ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W)
    (ψ : ValueState (Fin n) (ZMod 2) W) (hψ : ‖ψ‖=1) (T : ℕ) :
    PhysicalBitCircuit n (Fintype.card W+1) T
      (fun x=>(AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W)
        (runValue (modAddStep 2) (fun s=>(U s).toLinearIsometry) ψ x T)).ofLp) := by
  induction T with
  | zero =>
    have hb := PhysicalBitCircuit.initial (n:=n)
      (AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W) ψ).ofLp
      (agz_extended_initial_mass ψ hψ)
    have hm := PhysicalBitCircuit.mix (agzLiftedUnitary (U 0))
      (agzLiftedUnitary_unitary (U 0)) hb
    rw [agz_mix_extended] at hm
    exact hm
  | succ T ih =>
    have hq := PhysicalBitCircuit.query ih
    have he : bitQueryState canonicalIndex canonicalFlip
        (fun x=>(AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W)
          (runValue (modAddStep 2) (fun s=>(U s).toLinearIsometry) ψ x T)).ofLp)=
        (fun x=>(AiMath.QuantumAGZCompat.extendByZero (agzWorkspaceEmbedding n W)
          (modAddOracle 2 x (runValue (modAddStep 2) (fun s=>(U s).toLinearIsometry) ψ x T))).ofLp) := by
      funext x
      exact agz_embed_modAddOracle W _ x
    rw [he] at hq
    have hm := PhysicalBitCircuit.mix (agzLiftedUnitary (U (T+1)))
      (agzLiftedUnitary_unitary (U (T+1))) hq
    rw [agz_mix_extended] at hm
    simpa only [runValue_modAddStep_succ] using hm

#print axioms agz_runValue_physical
end AiMath.Quantum
