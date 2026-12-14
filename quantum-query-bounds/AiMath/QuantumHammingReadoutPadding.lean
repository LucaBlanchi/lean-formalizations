module

/-
Copyright (c) 2026. Released under Apache 2.0.
Adapted from google-deepmind/formal-papers at pinned revision
6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Computability/QueryComplexity/ExactQuantumComposition.lean.
The invariant-answer parking construction preserves every Born event mass,
not merely exact support, and adds no multiplicative query overhead.
-/
public import AiMath.QuantumHammingReadoutLift

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.BitString Cslib.Quantum PaperLib.QueryComplexity

 theorem readout_pad_mass_exists {n d T T' : ℕ} [NeZero d]
    {W X : Type} [Fintype W] (A : ReadoutAlgorithm n d W X T) (hTT' : T≤T') :
    ∃ (W' : Type) (_ : Fintype W') (B : ReadoutAlgorithm n d W' X T'),
      ∀ (x : Cube n) (P : X→Prop) [DecidablePred P],readoutMass B x P=readoutMass A x P := by
  classical
  by_cases hEq : T=T'
  · subst T'
    exact ⟨W,inferInstance,A,fun _ _ _=>rfl⟩
  have hlt : T<T':=lt_of_le_of_ne hTT' hEq
  let swapAns : Equiv.Perm (Fin n × ZMod d × (W × ZMod d)) :=
    { toFun := fun (i, b, w, b') => (i, b', w, b)
      invFun := fun (i, b, w, b') => (i, b', w, b)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  let eAns : (Fin n × ZMod d × (W × ZMod d)) ≃ (Fin n × W × ZMod d) × ZMod d :=
    { toFun := fun (i, b, w, b') => ((i, w, b'), b)
      invFun := fun ((i, w, b'), b) => (i, b, w, b')
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  let eW : (Fin n × ZMod d × (W × ZMod d)) ≃ ZMod d × (Fin n × ZMod d × W) :=
    { toFun := fun (i, b, w, b') => (b', (i, b, w))
      invFun := fun (b', (i, b, w)) => (i, b, w, b')
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  let emb0 : (Fin n × ZMod d × W) ↪ (Fin n × ZMod d × (W × ZMod d)) :=
    ⟨fun p => eW.symm (0, p), fun _ _ h => (Prod.mk.inj (eW.symm.injective h)).2⟩
  let qftOnAns := fiberUnitary eAns (fun _ => qftEquiv d)
  let parkGate := (permUnitary swapAns).trans qftOnAns.symm
  let unparkGate := qftOnAns.trans (permUnitary swapAns)
  let liftW (U : ValueState (Fin n) (ZMod d) W ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod d) W) :=
    fiberUnitary eW (fun _ => U)
  let init' := AiMath.QuantumAGZCompat.extendByZero emb0 A.init
  let U' : ℕ → ValueState (Fin n) (ZMod d) (W × ZMod d) ≃ₗᵢ[ℂ]
      ValueState (Fin n) (ZMod d) (W × ZMod d) := fun t =>
    if t < T then liftW (A.unitary t)
    else if t = T then (liftW (A.unitary T)).trans parkGate
    else if t = T' then unparkGate
    else LinearIsometryEquiv.refl ℂ _
  let A' : ReadoutAlgorithm n d (W × ZMod d) X T' :=
    { init := init'
      norm_init := by rw [LinearIsometry.norm_map, A.norm_init]
      unitary := U'
      readout := fun (i, b, w, _) => A.readout (i, b, w) }
  refine ⟨W × ZMod d,inferInstance,A',?_⟩
  intro x P hP
  have hvo : ∀ ψ : ValueState (Fin n) (ZMod d) W,
      modAddOracle d x (AiMath.QuantumAGZCompat.extendByZero emb0 ψ) =
        AiMath.QuantumAGZCompat.extendByZero emb0 (modAddOracle d x ψ) := fun ψ => by
    ext ⟨i, b, w, b'⟩
    rw [modAddOracle_apply]
    by_cases hb' : b' = 0
    · subst hb'
      change (AiMath.QuantumAGZCompat.extendByZero emb0 ψ).ofLp
          (emb0 (i, b - (if x i then 1 else 0), w)) =
        (AiMath.QuantumAGZCompat.extendByZero emb0 (modAddOracle d x ψ)).ofLp (emb0 (i, b, w))
      rw [agz_extend_apply_emb, agz_extend_apply_emb, modAddOracle_apply]
    · have hn1 : (i, b - (if x i then (1 : ZMod d) else 0), w, b') ∉ Set.range emb0 := by
        rintro ⟨⟨_, _, _⟩, h⟩; exact hb' (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
      have hn2 : (i, b, w, b') ∉ Set.range emb0 := by
        rintro ⟨⟨_, _, _⟩, h⟩; exact hb' (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
      rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hn1,
        AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hn2]
  have hrun_lt : ∀ t, t < T →
      runValue (modAddStep d) (fun s => (U' s).toLinearIsometry) init' x t =
        AiMath.QuantumAGZCompat.extendByZero emb0
          (runValue (modAddStep d) (fun s => (A.unitary s).toLinearIsometry) A.init x t) := by
    intro t ht
    induction t with
    | zero =>
      rw [runValue_modAddStep_zero, runValue_modAddStep_zero]
      simp only [U', ht, ↓reduceIte, init']
      exact hamming_fiberUnitary_extendByZero eW 0 (A.unitary 0) A.init
    | succ t ih =>
      rw [runValue_modAddStep_succ, runValue_modAddStep_succ, ih (by omega), hvo,
        show U' (t + 1) = liftW (A.unitary (t + 1)) by simp [U', ht]]
      exact hamming_fiberUnitary_extendByZero eW 0 (A.unitary (t + 1)) _
  have hrun_T : runValue (modAddStep d) (fun s => (U' s).toLinearIsometry) init' x T =
      parkGate (AiMath.QuantumAGZCompat.extendByZero emb0 (A.finalState x)) := by
    cases T with
    | zero =>
      rw [runValue_modAddStep_zero]
      simp only [U', lt_irrefl, ↓reduceIte, LinearIsometryEquiv.trans_apply, init',
        ReadoutAlgorithm.finalState, runValue_modAddStep_zero]
      congr 1; exact hamming_fiberUnitary_extendByZero eW 0 (A.unitary 0) A.init
    | succ T₀ =>
      rw [runValue_modAddStep_succ, hrun_lt T₀ (Nat.lt_succ_self T₀), hvo,
        show U' (T₀ + 1) = (liftW (A.unitary (T₀ + 1))).trans parkGate by simp [U']]
      simp only [LinearIsometryEquiv.trans_apply, ReadoutAlgorithm.finalState,
        runValue_modAddStep_succ]
      congr 1; exact hamming_fiberUnitary_extendByZero eW 0 (A.unitary (T₀ + 1)) _
  have hpark_inv : ∀ ψ : ValueState (Fin n) (ZMod d) W,
      modAddOracle d x (parkGate (AiMath.QuantumAGZCompat.extendByZero emb0 ψ)) =
        parkGate (AiMath.QuantumAGZCompat.extendByZero emb0 ψ) := fun ψ => by
    ext ⟨i, b, w, b'⟩
    rw [modAddOracle_apply]
    change (qftOnAns.symm (permUnitary swapAns
        (AiMath.QuantumAGZCompat.extendByZero emb0 ψ))).ofLp
        (i, b - (if x i then 1 else 0), w, b') =
      (qftOnAns.symm (permUnitary swapAns
        (AiMath.QuantumAGZCompat.extendByZero emb0 ψ))).ofLp (i, b, w, b')
    simp only [qftOnAns, fiberUnitary_symm_apply, eAns, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      qftEquiv_symm_apply, permUnitary_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp
    · have hn : (i, b', w, k) ∉ Set.range emb0 := by
        rintro ⟨⟨_, _, _⟩, h⟩; exact hk (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
      change _ * (AiMath.QuantumAGZCompat.extendByZero emb0 ψ).ofLp (i, b', w, k) =
        _ * (AiMath.QuantumAGZCompat.extendByZero emb0 ψ).ofLp (i, b', w, k)
      rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hn, mul_zero, mul_zero]
  have hrun_mid : ∀ t, T ≤ t → t < T' →
      runValue (modAddStep d) (fun s => (U' s).toLinearIsometry) init' x t =
        parkGate (AiMath.QuantumAGZCompat.extendByZero emb0 (A.finalState x)) := by
    intro t hTt ht'
    induction t, hTt using Nat.le_induction with
    | base => exact hrun_T
    | succ t hTt ih =>
      rw [runValue_modAddStep_succ, ih (by omega), hpark_inv,
        show U' (t + 1) = LinearIsometryEquiv.refl ℂ _ by
          simp [U', show ¬ t + 1 < T by omega, show t + 1 ≠ T by omega,
            show t + 1 ≠ T' by omega]]
      rfl
  have hfinal : A'.finalState x =
      AiMath.QuantumAGZCompat.extendByZero emb0 (A.finalState x) := by
    obtain ⟨t₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T' ≠ 0)
    change runValue (modAddStep d) (fun s => (U' s).toLinearIsometry) init' x (t₀ + 1) = _
    rw [runValue_modAddStep_succ, hrun_mid t₀ (by omega) (Nat.lt_succ_self t₀), hpark_inv,
      show U' (t₀ + 1) = unparkGate by
        simp [U', show ¬ t₀ + 1 < T by omega, show t₀ + 1 ≠ T by omega]]
    change (qftOnAns.trans (permUnitary swapAns))
      (((permUnitary swapAns).trans qftOnAns.symm) _) = _
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    ext ⟨i, b, w, b'⟩
    simp [permUnitary_apply, swapAns]
  unfold readoutMass
  rw [hfinal]
  exact extend_readout_mass emb0 (A.finalState x) A.readout A'.readout (fun _=>rfl) P

#print axioms readout_pad_mass_exists
end AiMath.Quantum.Hamming
