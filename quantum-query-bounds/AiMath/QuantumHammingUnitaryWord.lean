module

public import AiMath.QuantumHammingReadoutLift

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- A coherent modular-bit query program. Its gates and query count are
separate from its initial state; execution is defined on arbitrary inputs. -/
structure BitUnitaryWord (n : ℕ) (W : Type*) [Fintype W] where
  queries : ℕ
  gate : ℕ→ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W

namespace BitUnitaryWord
noncomputable def run {n : ℕ} {W : Type*} [Fintype W] (P : BitUnitaryWord n W)
    (x : Cube n) (v : ValueState (Fin n) (ZMod 2) W) :=
  runValue (modAddStep 2) (fun t=>(P.gate t).toLinearIsometry) v x P.queries

noncomputable def free {n : ℕ} {W : Type*} [Fintype W]
    (U : ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W) :
    BitUnitaryWord n W :=⟨0,fun _=>U⟩

noncomputable def query {n : ℕ} {W : Type*} [Fintype W]
    (U V : ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W) :
    BitUnitaryWord n W :=⟨1,fun t=>if t=0 then U else V⟩

noncomputable def andThen {n : ℕ} {W : Type*} [Fintype W]
    (P Q : BitUnitaryWord n W) : BitUnitaryWord n W where
  queries:=P.queries+Q.queries
  gate t:=if t<P.queries then P.gate t else if t=P.queries then
    (P.gate P.queries).trans (Q.gate 0) else Q.gate (t-P.queries)

 theorem run_free {n : ℕ} {W : Type*} [Fintype W]
    (U : ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W)
    (x : Cube n) (v : ValueState (Fin n) (ZMod 2) W) : (free U).run x v=U v := by
  exact runValue_modAddStep_zero _ _ _

 theorem run_query {n : ℕ} {W : Type*} [Fintype W]
    (U V : ValueState (Fin n) (ZMod 2) W≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) W)
    (x : Cube n) (v : ValueState (Fin n) (ZMod 2) W) :
    (query U V).run x v=V (modAddOracle 2 x (U v)) := by
  rw [run,show (query U V).queries=0+1 from rfl,runValue_modAddStep_succ,runValue_modAddStep_zero]
  simp [query]

 theorem run_andThen {n : ℕ} {W : Type*} [Fintype W]
    (P Q : BitUnitaryWord n W) (x : Cube n) (v : ValueState (Fin n) (ZMod 2) W) :
    (andThen P Q).run x v=Q.run x (P.run x v) := by
  let H:=andThen P Q
  have hprefix : ∀t,t<P.queries→
      runValue (modAddStep 2) (fun s=>(H.gate s).toLinearIsometry) v x t=
        runValue (modAddStep 2) (fun s=>(P.gate s).toLinearIsometry) v x t := by
    intro t ht
    induction t with
    | zero=>
      rw [runValue_modAddStep_zero,runValue_modAddStep_zero]
      simp only [H,andThen,ht,ite_true]
    | succ t ih=>
      rw [runValue_modAddStep_succ,runValue_modAddStep_succ,ih (by omega)]
      have hg : H.gate (t+1)=P.gate (t+1) :=by simp [H,andThen,ht]
      rw [hg]
  have hboundary :
      runValue (modAddStep 2) (fun s=>(H.gate s).toLinearIsometry) v x P.queries=
        Q.gate 0 (runValue (modAddStep 2) (fun s=>(P.gate s).toLinearIsometry) v x P.queries) := by
    cases hT : P.queries with
    | zero=>
      rw [runValue_modAddStep_zero,runValue_modAddStep_zero]
      have hg : H.gate 0=(P.gate 0).trans (Q.gate 0) :=by simp [H,andThen,hT]
      rw [hg]
      rfl
    | succ t=>
      rw [runValue_modAddStep_succ,runValue_modAddStep_succ,hprefix t (by omega)]
      have hg : H.gate (t+1)=(P.gate (t+1)).trans (Q.gate 0) :=by simp [H,andThen,hT]
      rw [hg]
      rfl
  have hsuffix : ∀s,
      runValue (modAddStep 2) (fun r=>(H.gate r).toLinearIsometry) v x (P.queries+s)=
        runValue (modAddStep 2) (fun r=>(Q.gate r).toLinearIsometry)
          (runValue (modAddStep 2) (fun r=>(P.gate r).toLinearIsometry) v x P.queries) x s := by
    intro s
    induction s with
    | zero=>simpa only [Nat.add_zero,runValue_modAddStep_zero] using hboundary
    | succ s ih=>
      rw [←Nat.add_assoc,runValue_modAddStep_succ,runValue_modAddStep_succ,ih]
      have hg : H.gate (P.queries+s+1)=Q.gate (s+1) :=by
        simp [H,andThen,show ¬P.queries+s+1<P.queries by omega,
          show P.queries+s+1≠P.queries by omega,show P.queries+s+1-P.queries=s+1 by omega]
      rw [hg]
  exact hsuffix Q.queries

noncomputable def iterateWord {n : ℕ} {W : Type*} [Fintype W]
    (P : BitUnitaryWord n W) : ℕ→BitUnitaryWord n W
  | 0=>free (LinearIsometryEquiv.refl ℂ _)
  | k+1=>andThen (iterateWord P k) P

 theorem repeat_queries {n : ℕ} {W : Type*} [Fintype W] (P : BitUnitaryWord n W) (k : ℕ) :
    (iterateWord P k).queries=k*P.queries := by
  induction k with
  | zero=>simp [iterateWord,free]
  | succ k ih=>simp only [iterateWord,andThen,ih,Nat.succ_mul]

 theorem run_repeat {n : ℕ} {W : Type*} [Fintype W] (P : BitUnitaryWord n W) (k : ℕ)
    (x : Cube n) (v : ValueState (Fin n) (ZMod 2) W) :
    (iterateWord P k).run x v=(P.run x)^[k] v := by
  induction k with
  | zero=>rw [iterateWord,run_free];rfl
  | succ k ih=>rw [iterateWord,run_andThen,ih,Function.iterate_succ_apply']

noncomputable def toReadout {n : ℕ} {W X : Type*} [Fintype W] (P : BitUnitaryWord n W)
    (v : ValueState (Fin n) (ZMod 2) W) (hv : ‖v‖=1) (out : Fin n×ZMod 2×W→X) :
    ReadoutAlgorithm n 2 W X P.queries :=⟨v,hv,P.gate,out⟩

 theorem toReadout_finalState {n : ℕ} {W X : Type*} [Fintype W] (P : BitUnitaryWord n W)
    (v : ValueState (Fin n) (ZMod 2) W) (hv : ‖v‖=1) (out : Fin n×ZMod 2×W→X) (x : Cube n) :
    (toReadout P v hv out).finalState x=P.run x v :=rfl

#print axioms run_andThen
#print axioms run_repeat
end BitUnitaryWord
end AiMath.Quantum.Hamming
