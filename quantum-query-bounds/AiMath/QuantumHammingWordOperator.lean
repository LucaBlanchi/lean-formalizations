module

public import AiMath.QuantumHammingUnitaryWord

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
namespace BitUnitaryWord

/-- Semantic unitary of the already specified physical query word. Its
input dependence comes only from the actual oracle, not from free gates. -/
noncomputable def prefixOperator {n:ℕ} {W:Type*} [Fintype W]
    (P:BitUnitaryWord n W) (x:Cube n) :
    ℕ→(ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W)
  | 0=>P.gate 0
  | t+1=>(prefixOperator P x t).trans ((modAddOracle 2 x).trans (P.gate (t+1)))

 theorem prefixOperator_apply {n:ℕ} {W:Type*} [Fintype W]
    (P:BitUnitaryWord n W) (x:Cube n) (t:ℕ)
    (v:ValueState (Fin n) (ZMod 2) W) :
    prefixOperator P x t v=runValue (modAddStep 2) (fun s=>(P.gate s).toLinearIsometry) v x t := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    change P.gate (t+1) (modAddOracle 2 x (prefixOperator P x t v))=_
    rw [ih,runValue_modAddStep_succ]

noncomputable def operator {n:ℕ} {W:Type*} [Fintype W]
    (P:BitUnitaryWord n W) (x:Cube n) :
    ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W :=
  prefixOperator P x P.queries

 theorem operator_apply {n:ℕ} {W:Type*} [Fintype W]
    (P:BitUnitaryWord n W) (x:Cube n) (v:ValueState (Fin n) (ZMod 2) W) :
    P.operator x v=P.run x v :=prefixOperator_apply P x P.queries v

 theorem run_norm {n:ℕ} {W:Type*} [Fintype W]
    (P:BitUnitaryWord n W) (x:Cube n) (v:ValueState (Fin n) (ZMod 2) W) :
    ‖P.run x v‖=‖v‖ := by rw [←operator_apply];exact (P.operator x).norm_map v

 theorem operator_andThen {n:ℕ} {W:Type*} [Fintype W]
    (P Q:BitUnitaryWord n W) (x:Cube n) :
    (P.andThen Q).operator x=(P.operator x).trans (Q.operator x) := by
  ext v : 1
  simp only [operator_apply,LinearIsometryEquiv.trans_apply,run_andThen]

#print axioms operator_andThen
end BitUnitaryWord
end AiMath.Quantum.Hamming
