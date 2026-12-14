module

/-
Copyright (c) 2026. Released under Apache 2.0.
Adapted from google-deepmind/formal-papers at pinned revision
6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Computability/QueryComplexity/ExactQuantumComposition.lean.
The original exact-support conclusion is replaced by the full Born-mass
identity. No exactness assumption is imposed on either component.
-/
public import AiMath.QuantumHammingReadoutLift

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.BitString Cslib.Quantum PaperLib.QueryComplexity

 theorem readout_bind_mass_exists {n T₁ T₂ : ℕ} [NeZero n]
    {X₁ X₂ W₁ : Type} [Fintype X₁] [Fintype W₁]
    (A₁ : ReadoutAlgorithm n 2 W₁ X₁ T₁)
    (W₂ : X₁→Type) [∀a,Fintype (W₂ a)]
    (A₂ : ∀a,ReadoutAlgorithm n 2 (W₂ a) X₂ T₂) :
    ∃ (W : Type) (_ : Fintype W) (B : ReadoutAlgorithm n 2 W X₂ (T₁+T₂)),
      ∀ (x : Cube n) (P : X₂→Prop) [DecidablePred P],
        readoutMass B x P=
          ∑g : Fin n×ZMod 2×W₁,Complex.normSq ((A₁.finalState x).ofLp g)*
            readoutMass (A₂ (A₁.readout g)) x P := by
  classical
  have hW₁ne : Nonempty W₁ := by
    by_contra hempty
    have : IsEmpty W₁ := not_nonempty_iff.mp hempty
    have : A₁.init = 0 := Subsingleton.elim _ _
    have h0 : ‖A₁.init‖ = 0 := by rw [this, norm_zero]
    linarith [A₁.norm_init]
  have hW₂ne : ∀ a : X₁, Nonempty (W₂ a) := fun a => by
    by_contra hempty
    have : IsEmpty (W₂ a) := not_nonempty_iff.mp hempty
    have : (A₂ a).init = 0 := Subsingleton.elim _ _
    have h0 : ‖(A₂ a).init‖ = 0 := by rw [this, norm_zero]
    linarith [(A₂ a).norm_init]
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let w₁₀ : W₁ := hW₁ne.some
  let a₀ : X₁ := A₁.readout (i₀, 0, w₁₀)
  let W₂u : Type := Σ a : X₁, W₂ a
  let w₂₀ : W₂u := ⟨a₀, (hW₂ne a₀).some⟩
  let x₂₀ : X₂ := (A₂ a₀).readout (i₀, 0, (hW₂ne a₀).some)
  let emb₂ (a : X₁) : W₂ a ↪ W₁ × W₂u :=
    ⟨fun w => (w₁₀, ⟨a,w⟩), fun u v h=>
      eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj h).2).2⟩
  let B₂ (a : X₁) : ReadoutAlgorithm n 2 (W₁ × W₂u) X₂ T₂ :=
    (A₂ a).liftWorkspace (emb₂ a) x₂₀
  let G : Type := Fin n × ZMod 2 × W₁
  let g₀ : G := (i₀, 0, w₁₀)
  let e1 : (Fin n × ZMod 2 × (W₁ × W₂u × G)) ≃ (W₂u × G) × (Fin n × ZMod 2 × W₁) :=
    { toFun := fun (i, b, w₁, w₂, g) => ((w₂, g), (i, b, w₁))
      invFun := fun ((w₂, g), (i, b, w₁)) => (i, b, w₁, w₂, g)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl }
  let e2 : (Fin n × ZMod 2 × (W₁ × W₂u × G)) ≃ G × (Fin n × ZMod 2 × (W₁ × W₂u)) :=
    { toFun := fun (i, b, w₁, w₂, g) => (g, (i, b, w₁, w₂))
      invFun := fun (g, (i, b, w₁, w₂)) => (i, b, w₁, w₂, g)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  let lift1 (U : ValueState (Fin n) (ZMod 2) W₁ ≃ₗᵢ[ℂ] ValueState (Fin n) (ZMod 2) W₁) :=
    fiberUnitary e1 (fun _ => U)
  let ctrl2 (F : G → (ValueState (Fin n) (ZMod 2) (W₁ × W₂u) ≃ₗᵢ[ℂ]
      ValueState (Fin n) (ZMod 2) (W₁ × W₂u))) :=
    fiberUnitary e2 F
  let swapG : Equiv.Perm (Fin n × ZMod 2 × (W₁ × W₂u × G)) :=
    { toFun := fun (i, b, w₁, w₂, g) => (g.1, g.2.1, g.2.2, w₂, (i, b, w₁))
      invFun := fun (i, b, w₁, w₂, g) => (g.1, g.2.1, g.2.2, w₂, (i, b, w₁))
      left_inv := fun ⟨_, _, _, _, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _, ⟨_, _, _⟩⟩ => rfl }
  let prep2 := ctrl2 fun p : G =>
    let B := B₂ (A₁.readout p)
    prepareUnitary (i₀, (0 : ZMod 2), w₁₀, w₂₀) (B.unitary 0 B.init)
      (by rw [(B.unitary 0).norm_map, B.norm_init])
  let transGate := ((lift1 (A₁.unitary T₁)).trans (permUnitary swapG)).trans prep2
  let Ubind : ℕ → ValueState (Fin n) (ZMod 2) (W₁ × W₂u × G) ≃ₗᵢ[ℂ]
      ValueState (Fin n) (ZMod 2) (W₁ × W₂u × G) := fun t =>
    if t < T₁ then lift1 (A₁.unitary t)
    else if t = T₁ then transGate
    else ctrl2 fun p : G => (B₂ (A₁.readout p)).unitary (t - T₁)
  let embInit : (Fin n × ZMod 2 × W₁) ↪ (Fin n × ZMod 2 × (W₁ × W₂u × G)) :=
    ⟨fun p => e1.symm ((w₂₀, g₀), p), fun _ _ h => (Prod.mk.inj (e1.symm.injective h)).2⟩
  let initBind := AiMath.QuantumAGZCompat.extendByZero embInit A₁.init
  let Abind : ReadoutAlgorithm n 2 (W₁ × W₂u × G) X₂ (T₁ + T₂) :=
    { init := initBind
      norm_init := by rw [LinearIsometry.norm_map, A₁.norm_init]
      unitary := Ubind
      readout := fun (i, b, w₁, w₂, g) => (B₂ (A₁.readout g)).readout (i, b, w₁, w₂) }
  refine ⟨W₁ × W₂u × G,inferInstance,Abind,?_⟩
  intro x P hP
  have hvo : ∀ ψ : ValueState (Fin n) (ZMod 2) W₁,
      modAddOracle 2 x (AiMath.QuantumAGZCompat.extendByZero embInit ψ) =
        AiMath.QuantumAGZCompat.extendByZero embInit (modAddOracle 2 x ψ) := fun ψ => by
    ext ⟨i, b, w₁, w₂, g⟩
    rw [modAddOracle_apply]
    by_cases hwg : w₂ = w₂₀ ∧ g = g₀
    · obtain ⟨rfl, rfl⟩ := hwg
      change (AiMath.QuantumAGZCompat.extendByZero embInit ψ).ofLp
          (embInit (i, b - (if x i then 1 else 0), w₁)) =
        (AiMath.QuantumAGZCompat.extendByZero embInit (modAddOracle 2 x ψ)).ofLp
          (embInit (i, b, w₁))
      rw [agz_extend_apply_emb, agz_extend_apply_emb, modAddOracle_apply]
    · have hnot : ∀ b' : ZMod 2, (i, b', w₁, w₂, g) ∉ Set.range embInit := fun b' => by
        rintro ⟨⟨_, _, _⟩, h⟩
        have hpair : (w₂₀, g₀) = (w₂, g) :=
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
        exact hwg ⟨(Prod.mk.inj hpair).1.symm, (Prod.mk.inj hpair).2.symm⟩
      rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero (hnot _),
        AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero (hnot _)]
  have hphase1 : ∀ t, t < T₁ →
      runValue (modAddStep 2) (fun s => (Ubind s).toLinearIsometry) initBind x t =
        AiMath.QuantumAGZCompat.extendByZero embInit
          (runValue (modAddStep 2) (fun s => (A₁.unitary s).toLinearIsometry) A₁.init x t) := by
    intro t ht
    induction t with
    | zero =>
      rw [runValue_modAddStep_zero, runValue_modAddStep_zero]
      simp only [Ubind, ht, ↓reduceIte, initBind]
      exact hamming_fiberUnitary_extendByZero e1 (w₂₀, g₀) (A₁.unitary 0) A₁.init
    | succ t ih =>
      rw [runValue_modAddStep_succ, runValue_modAddStep_succ, ih (by omega), hvo,
        show Ubind (t + 1) = lift1 (A₁.unitary (t + 1)) by simp [Ubind, ht]]
      exact hamming_fiberUnitary_extendByZero e1 (w₂₀, g₀) (A₁.unitary (t + 1)) _
  let gSlice (ψ : ValueState (Fin n) (ZMod 2) (W₁ × W₂u × G)) (g : G) :
      ValueState (Fin n) (ZMod 2) (W₁ × W₂u) :=
    WithLp.toLp 2 fun (i, b, w₁, w₂) => ψ.ofLp (i, b, w₁, w₂, g)
  have hmid : ∀ g : G,
      gSlice (runValue (modAddStep 2) (fun s => (Ubind s).toLinearIsometry) initBind x T₁) g =
        (A₁.finalState x).ofLp g •
          ((B₂ (A₁.readout g)).unitary 0 (B₂ (A₁.readout g)).init) := by
    intro g
    have hstepT : runValue (modAddStep 2) (fun s => (Ubind s).toLinearIsometry) initBind x T₁ =
        prep2 (permUnitary swapG
          (AiMath.QuantumAGZCompat.extendByZero embInit (A₁.finalState x))) := by
      cases T₁ with
      | zero =>
        rw [runValue_modAddStep_zero]
        simp only [Ubind, lt_irrefl, ↓reduceIte, transGate, LinearIsometryEquiv.trans_apply,
          initBind, ReadoutAlgorithm.finalState, runValue_modAddStep_zero]
        congr 2; exact hamming_fiberUnitary_extendByZero e1 (w₂₀, g₀) (A₁.unitary 0) A₁.init
      | succ T₀ =>
        rw [runValue_modAddStep_succ, hphase1 T₀ (Nat.lt_succ_self T₀), hvo,
          show Ubind (T₀ + 1) = transGate by simp [Ubind]]
        simp only [transGate, LinearIsometryEquiv.trans_apply, ReadoutAlgorithm.finalState,
          runValue_modAddStep_succ]
        congr 2; exact hamming_fiberUnitary_extendByZero e1 (w₂₀, g₀) (A₁.unitary (T₀ + 1)) _
    rw [hstepT]
    have hsw : gSlice (permUnitary swapG
        (AiMath.QuantumAGZCompat.extendByZero embInit (A₁.finalState x))) g =
        (A₁.finalState x).ofLp g • ket (i₀, (0 : ZMod 2), w₁₀, w₂₀) := by
      ext ⟨i, b, w₁, w₂⟩
      simp only [gSlice, permUnitary_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
      change (AiMath.QuantumAGZCompat.extendByZero embInit (A₁.finalState x)).ofLp
        (g.1, g.2.1, g.2.2, w₂, (i, b, w₁)) = _
      by_cases hq : (i, b, w₁, w₂) = (i₀, 0, w₁₀, w₂₀)
      · rcases hq with ⟨rfl, rfl, rfl, rfl⟩
        change (AiMath.QuantumAGZCompat.extendByZero embInit (A₁.finalState x)).ofLp
          (embInit g) = _
        rw [agz_extend_apply_emb]
        simp
      · have hn : (g.1, g.2.1, g.2.2, w₂, (i, b, w₁)) ∉ Set.range embInit := by
          rintro ⟨⟨_, _, _⟩, h⟩
          apply hq
          have hpair : (w₂₀, g₀) = (w₂, (i, b, w₁)) :=
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
          have hw2 : w₂ = w₂₀ := (Prod.mk.inj hpair).1.symm
          have hib : (i, b, w₁) = g₀ := (Prod.mk.inj hpair).2.symm
          rcases Prod.mk.inj (Prod.mk.inj hib).2 with ⟨rfl, rfl⟩
          exact Prod.ext (Prod.mk.inj hib).1 (Prod.ext rfl (Prod.ext rfl hw2))
        rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hn]
        simp [hq]
    ext ⟨i, b, w₁, w₂⟩
    simp only [gSlice, prep2, ctrl2, fiberUnitary_apply, e2, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    change (prepareUnitary (i₀, (0 : ZMod 2), w₁₀, w₂₀) _ _
      (gSlice (permUnitary swapG
        (AiMath.QuantumAGZCompat.extendByZero embInit (A₁.finalState x))) g)).ofLp _ = _
    rw [hsw, map_smul, prepareUnitary_ket]
  have hphase2 : ∀ (s : ℕ) (g : G),
      gSlice (runValue (modAddStep 2) (fun r => (Ubind r).toLinearIsometry) initBind x (T₁ + s)) g =
        (A₁.finalState x).ofLp g •
          runValue (modAddStep 2) (fun r => ((B₂ (A₁.readout g)).unitary r).toLinearIsometry)
            (B₂ (A₁.readout g)).init x s := by
    intro s g
    induction s with
    | zero => simpa [runValue_modAddStep_zero] using hmid g
    | succ s ih =>
      rw [← Nat.add_assoc, runValue_modAddStep_succ, runValue_modAddStep_succ]
      have hUs : Ubind (T₁ + s + 1) =
          ctrl2 fun g' : G => (B₂ (A₁.readout g')).unitary (s + 1) := by
        simp [Ubind, show ¬ T₁ + s + 1 < T₁ by omega, show T₁ + s + 1 ≠ T₁ by omega,
          show T₁ + s + 1 - T₁ = s + 1 by omega]
      have hslice_ctrl : ∀ φ, gSlice (Ubind (T₁ + s + 1) φ) g =
          (B₂ (A₁.readout g)).unitary (s + 1) (gSlice φ g) := fun φ => by
        rw [hUs]; ext ⟨i, b, w₁, w₂⟩; simp [gSlice, ctrl2, fiberUnitary_apply, e2]
      have hslice_vo : ∀ φ, gSlice (modAddOracle 2 x φ) g =
          modAddOracle 2 x (gSlice φ g) := fun φ => by ext ⟨i, b, w₁, w₂⟩; simp [gSlice]
      rw [hslice_ctrl, hslice_vo, ih, map_smul, map_smul]
  have hfinal (i : Fin n) (b : ZMod 2) (w₁ : W₁) (w₂ : W₂u) (g : G) :
      (Abind.finalState x).ofLp (i,b,w₁,w₂,g)=
        (A₁.finalState x).ofLp g*((B₂ (A₁.readout g)).finalState x).ofLp (i,b,w₁,w₂) := by
    have hh:=congrArg (fun φ=>φ.ofLp (i,b,w₁,w₂)) (hphase2 T₂ g)
    simpa only [gSlice,Abind,ReadoutAlgorithm.finalState,PiLp.smul_apply,smul_eq_mul] using hh
  unfold readoutMass
  calc
    _ = ∑g : G,∑q : Fin n×ZMod 2×(W₁×W₂u),
        if P ((B₂ (A₁.readout g)).readout q) then
          Complex.normSq ((A₁.finalState x).ofLp g)*
            Complex.normSq (((B₂ (A₁.readout g)).finalState x).ofLp q) else 0 := by
      rw [←Fintype.sum_prod_type']
      apply Fintype.sum_equiv e2
      intro p
      rcases p with ⟨i,b,w₁,w₂,g⟩
      change (if P ((B₂ (A₁.readout g)).readout (i,b,w₁,w₂)) then
        Complex.normSq ((Abind.finalState x).ofLp (i,b,w₁,w₂,g)) else 0)=
        (if P ((B₂ (A₁.readout g)).readout (i,b,w₁,w₂)) then
          Complex.normSq ((A₁.finalState x).ofLp g)*
            Complex.normSq (((B₂ (A₁.readout g)).finalState x).ofLp (i,b,w₁,w₂)) else 0)
      rw [hfinal,Complex.normSq_mul]
    _ = ∑g : G,Complex.normSq ((A₁.finalState x).ofLp g)*
        readoutMass (B₂ (A₁.readout g)) x P := by
      apply Finset.sum_congr rfl
      intro g _
      unfold readoutMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      split_ifs <;>simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [show readoutMass (B₂ (A₁.readout g)) x P=
          readoutMass (A₂ (A₁.readout g)) x P from
        readoutMass_liftWorkspace (A₂ (A₁.readout g)) (emb₂ (A₁.readout g)) x₂₀ x P]
      rfl

#print axioms readout_bind_mass_exists
end AiMath.Quantum.Hamming
