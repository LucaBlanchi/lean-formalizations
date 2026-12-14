module

public import AiMath.QuantumHammingPreparationRadial
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- Reversible erasure of a stored target by a known data label. The data
register is left unchanged, so this is a permutation on the whole space. -/
def targetEraseEquiv {σ:Type*} (r:ℕ) (label:σ→ZMod r) :
    ZMod r×σ≃ZMod r×σ where
  toFun p:=(p.1-label p.2,p.2)
  invFun p:=(p.1+label p.2,p.2)
  left_inv p:=by simp
  right_inv p:=by simp

noncomputable def targetEraseUnitary {σ:Type*} [Fintype σ] (r:ℕ) [NeZero r]
    (label:σ→ZMod r) :
    EuclideanSpace ℂ (ZMod r×σ)≃ₗᵢ[ℂ]EuclideanSpace ℂ (ZMod r×σ) :=
  reindexUnitary (targetEraseEquiv r label)

 theorem targetEraseUnitary_supported {σ:Type*} [Fintype σ] (r:ℕ) [NeZero r]
    (label:σ→ZMod r) (j:ZMod r) (v:EuclideanSpace ℂ σ)
    (h:∀s,label s≠j→v.ofLp s=0) :
    targetEraseUnitary r label (prodState (ket j) v)=prodState (ket 0) v := by
  ext p
  rw [targetEraseUnitary,reindexUnitary_apply]
  simp only [prodState_apply]
  change (ket j).ofLp (p.1+label p.2)*v.ofLp p.2=(ket 0).ofLp p.1*v.ofLp p.2
  by_cases hs:label p.2=j
  · simp [ket_apply,hs]
  · rw [h p.2 hs]
    simp

/-- Only failure ports carry the up state; their matching cardinality is
known classical register data. Junk is assigned an arbitrary known label. -/
def upPortLayer {n:ℕ} : MatchingWalkPort n→ℕ
  | some ⟨M,none⟩=>M.val.card
  | _=>0

 theorem radial_up_layer_support (n j:ℕ) (x:Cube n) (p:MatchingWalkPort n)
    (h:(upPortLayer p:ZMod (n+1))≠(j:ZMod (n+1))) :
    (matchingRadialPhysicalState n j x true).ofLp p=0 := by
  cases p with
  | none=>exact radial_up_dummy_value n j x
  | some p=>
    obtain ⟨M,p⟩:=p
    cases p with
    | none=>
      rw [radial_up_failure_value,matchingLayerFullState_apply]
      have hc:M.val.card≠j := by
        intro he
        apply h
        simp [upPortLayer,he]
      simp [hc]
    | some ik=>exact radial_up_pair_value n j x M ik.1 ik.2

/-- On every accepted layer the target register becomes exactly zero.
Hence it does not retain which-layer information that would destroy the
coherent packet. No unknown-input computation occurs in this gate. -/
theorem radial_up_target_erasure (n j:ℕ) (x:Cube n) :
    targetEraseUnitary (n+1) (fun p:MatchingWalkPort n=>(upPortLayer p:ZMod (n+1)))
      (prodState (ket (j:ZMod (n+1))) (matchingRadialPhysicalState n j x true))=
      prodState (ket 0) (matchingRadialPhysicalState n j x true) := by
  apply targetEraseUnitary_supported
  exact radial_up_layer_support n j x

#print axioms radial_up_target_erasure
end AiMath.Quantum.Hamming
