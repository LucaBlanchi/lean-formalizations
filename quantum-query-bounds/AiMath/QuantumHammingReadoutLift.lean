module

/-
Copyright (c) 2026. Released under Apache 2.0.
Adapted from google-deepmind/formal-papers at pinned revision
6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Computability/QueryComplexity/ExactQuantumComposition.lean.
These are operator/run identities, with no exact-support assumption.
-/
public import AiMath.QuantumHammingReadoutMass
public import AiMath.QuantumAGZEmbeddingDynamics

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.BitString Cslib.Quantum PaperLib.QueryComplexity

theorem hamming_fiberUnitary_extendByZero {P B A : Type*} [Fintype P] [Fintype B] [Fintype A]
    (e : P ≃ B × A) (b₀ : B) (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (ψ : EuclideanSpace ℂ A) :
    let j : A ↪ P := ⟨fun a => e.symm (b₀, a), fun _ _ h => (Prod.mk.inj (e.symm.injective h)).2⟩
    fiberUnitary e (fun _ => U) (AiMath.QuantumAGZCompat.extendByZero j ψ) =
      AiMath.QuantumAGZCompat.extendByZero j (U ψ) := by
  classical
  intro j
  ext p
  rw [fiberUnitary_apply]
  by_cases hb : (e p).1 = b₀
  · have hp : p = j (e p).2 := by
      change p = e.symm (b₀, (e p).2)
      rw [← hb, e.symm_apply_apply]
    have harg : (WithLp.toLp 2 fun a =>
        (AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp (e.symm ((e p).1, a))) = ψ := by
      ext a; rw [hb]; exact agz_extend_apply_emb j ψ a
    rw [harg]
    conv_rhs => rw [hp]
    rw [agz_extend_apply_emb]
  · have hnot : p ∉ Set.range j := by
      rintro ⟨a, rfl⟩
      apply hb
      change (e (e.symm (b₀, a))).1 = b₀
      rw [e.apply_symm_apply]
    have hzero : (WithLp.toLp 2 fun a =>
        (AiMath.QuantumAGZCompat.extendByZero j ψ).ofLp (e.symm ((e p).1, a))) = 0 := by
      ext a
      have ha : e.symm ((e p).1, a) ∉ Set.range j := by
        rintro ⟨a', h⟩
        exact hb (Prod.mk.inj (e.symm.injective h)).1.symm
      exact AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero ha ψ
    rw [hzero, map_zero, AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hnot]
    rfl

theorem hamming_runValue_directSum {k m d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (emb : (Fin k × ZMod d₁ × W₁) ↪ (Fin m × ZMod d₂ × W₂))
    (U : ℕ → ValueState (Fin k) (ZMod d₁) W₁ ≃ₗᵢ[ℂ] ValueState (Fin k) (ZMod d₁) W₁)
    (ψ₀ : ValueState (Fin k) (ZMod d₁) W₁)
    (x₁ : BitString k) (x₂ : BitString m)
    (hvo : ∀ ψ, modAddOracle d₂ x₂ (AiMath.QuantumAGZCompat.extendByZero emb ψ) =
      AiMath.QuantumAGZCompat.extendByZero emb (modAddOracle d₁ x₁ ψ)) (t : ℕ) :
    runValue (modAddStep d₂) (fun s => (directSumUnitary emb (U s)).toLinearIsometry)
        (AiMath.QuantumAGZCompat.extendByZero emb ψ₀) x₂ t =
      AiMath.QuantumAGZCompat.extendByZero emb
        (runValue (modAddStep d₁) (fun s => (U s).toLinearIsometry) ψ₀ x₁ t) := by
  induction t with
  | zero =>
    rw [runValue_modAddStep_zero, runValue_modAddStep_zero]
    exact agz_directSumUnitary_extend emb (U 0) ψ₀
  | succ t ih =>
    rw [runValue_modAddStep_succ, runValue_modAddStep_succ, ih, hvo,
      agz_directSumUnitary_extend]

noncomputable def readoutWorkspaceEmbedding {n d : ℕ} {W W' : Type*} (j : W↪W') :
    (Fin n×ZMod d×W)↪(Fin n×ZMod d×W') where
  toFun p:=(p.1,p.2.1,j p.2.2)
  inj' p q h:=by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (j.injective h.2.2))

 theorem readout_liftWorkspace_state {n d T : ℕ} [NeZero d]
    {W W' X : Type*} [Fintype W] [Fintype W']
    (A : ReadoutAlgorithm n d W X T) (j : W↪W') (x₀ : X) (x : Cube n) :
    (A.liftWorkspace j x₀).finalState x=
      AiMath.QuantumAGZCompat.extendByZero (readoutWorkspaceEmbedding j) (A.finalState x) := by
  classical
  let emb:=readoutWorkspaceEmbedding (n:=n) (d:=d) j
  have hvo : ∀ψ : ValueState (Fin n) (ZMod d) W,
      modAddOracle d x (AiMath.QuantumAGZCompat.extendByZero emb ψ)=
        AiMath.QuantumAGZCompat.extendByZero emb (modAddOracle d x ψ) := by
    intro ψ
    ext ⟨i,b,w'⟩
    rw [modAddOracle_apply]
    by_cases hw : w'∈Set.range j
    · obtain ⟨w,rfl⟩:=hw
      change (AiMath.QuantumAGZCompat.extendByZero emb ψ).ofLp
        (emb (i,b-(if x i then 1 else 0),w))=
          (AiMath.QuantumAGZCompat.extendByZero emb (modAddOracle d x ψ)).ofLp (emb (i,b,w))
      rw [agz_extend_apply_emb,agz_extend_apply_emb,modAddOracle_apply]
    · have hnot (b' : ZMod d) : (i,b',w')∉Set.range emb := by
        rintro ⟨⟨_,_,w⟩,h⟩
        exact hw ⟨w,(Prod.mk.inj (Prod.mk.inj h).2).2⟩
      rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero (hnot _),
        AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero (hnot _)]
  exact hamming_runValue_directSum emb A.unitary A.init x x hvo T

 theorem readout_liftWorkspace_label {n d T : ℕ} [NeZero d]
    {W W' X : Type*} [Fintype W] [Fintype W']
    (A : ReadoutAlgorithm n d W X T) (j : W↪W') (x₀ : X)
    (p : Fin n×ZMod d×W) :
    (A.liftWorkspace j x₀).readout (readoutWorkspaceEmbedding j p)=A.readout p := by
  classical
  rcases p with ⟨i,b,w⟩
  have hw : j w∈Set.range j:=⟨w,rfl⟩
  have he : (Equiv.ofInjective j j.injective).symm ⟨j w,hw⟩=w :=
    (Equiv.ofInjective j j.injective).symm_apply_apply w
  unfold ReadoutAlgorithm.liftWorkspace
  change (if h : j w∈Set.range j then
    A.readout (i,b,(Equiv.ofInjective j j.injective).symm ⟨j w,h⟩) else x₀)=A.readout (i,b,w)
  rw [dif_pos hw,he]

 theorem readoutMass_liftWorkspace {n d T : ℕ} [NeZero d]
    {W W' X : Type*} [Fintype W] [Fintype W']
    (A : ReadoutAlgorithm n d W X T) (j : W↪W') (x₀ : X)
    (x : Cube n) (P : X→Prop) [DecidablePred P] :
    readoutMass (A.liftWorkspace j x₀) x P=readoutMass A x P := by
  unfold readoutMass
  rw [readout_liftWorkspace_state]
  exact extend_readout_mass (readoutWorkspaceEmbedding j) (A.finalState x)
    A.readout (A.liftWorkspace j x₀).readout (readout_liftWorkspace_label A j x₀) P

#print axioms readoutMass_liftWorkspace
end AiMath.Quantum.Hamming
