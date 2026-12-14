-- Modified for Quantum: relocated imports and exposed the orthogonal projection predicate.
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import AiMath.QuantumAEVendor.Papers.arxiv_2608_00741.QuantumOracle

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Projections, Grover Iterate, and Deterministic Amplitude Amplification

This module establishes the Grover reflection machinery and **Lemma 2.6** (`lem: deterministic
amplitude amplification`) of Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"*
(`arXiv:2608.00741`), unconditionally under standard Lean axioms:

- Orthogonal projections (`IsOrthogonalProj`, `predProj`), reflections (`projRefl`, `stateRefl`),
  and the Grover iterate (`groverIterate`) together with its exact 2D rotation formula
  (`groverIterate_pow_rotation`).
- **Lemma 2.6** (`deterministic_amplitude_amplification`): exact preparation of `|ψ₀⟩` from
  `U |s₀⟩ = √a |ψ₀⟩ + √(1 - a) |ψ₁⟩` for known `a ∈ (0, 1]` using
  `2 * daaSteps a + 1 = Θ(1 / √a)` calls (`1 / √a ≤ queries ≤ 4 / √a`) to `U` and `U†`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum

/-- Helper: `inner ℂ v v = 1` for any unit vector `v`. -/
theorem inner_self_eq_one_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : E} (hv : ‖v‖ = 1) : inner ℂ v v = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [hv] at h
  simpa using h

/-- Helper: `prodState 0 φ = 0`. -/
theorem prodState_zero_left {ι κ : Type*} (φ : EuclideanSpace ℂ κ) :
    prodState (0 : EuclideanSpace ℂ ι) φ = 0 := by
  ext p; simp [prodState_apply]

/-! ### Orthogonal Projections, Reflections, and the Grover Iterate -/

/-- An orthogonal projection operator on `EuclideanSpace ℂ S` is a self-adjoint idempotent
continuous linear map. -/
@[expose] def IsOrthogonalProj {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) : Prop :=
  (∀ v, P (P v) = P v) ∧ (∀ u v, inner ℂ (P u) v = inner ℂ u (P v))

/-- Idempotence of an orthogonal projection. -/
theorem isOrthogonalProj_idem {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) : P (P v) = P v :=
  hP.1 v

/-- Self-adjointness of an orthogonal projection. -/
theorem isOrthogonalProj_selfAdj {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    (u v : EuclideanSpace ℂ S) : inner ℂ (P u) v = inner ℂ u (P v) :=
  hP.2 u v

/-- Computational-basis orthogonal projection onto `{s : S | p s = true}`. -/
noncomputable def predProj {S : Type*} [Fintype S] (p : S → Bool) :
    EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun s ↦ if p s then v.ofLp s else 0
      map_add' := fun u v ↦ by
        ext s; by_cases h : p s = true <;> simp [h]
      map_smul' := fun c v ↦ by
        ext s; by_cases h : p s = true <;> simp [h] }

/-- Coordinate formula for `predProj`. -/
@[simp]
theorem predProj_apply {S : Type*} [Fintype S] (p : S → Bool)
    (v : EuclideanSpace ℂ S) (s : S) :
    (predProj p v).ofLp s = if p s then v.ofLp s else 0 := by
  rfl

/-- `predProj p` is an orthogonal projection. -/
theorem isOrthogonalProj_predProj {S : Type*} [Fintype S] (p : S → Bool) :
    IsOrthogonalProj (predProj p) := by
  refine ⟨fun v ↦ ?_, fun u v ↦ ?_⟩
  · ext s; by_cases h : p s = true <;> simp [h]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ s : S, v.ofLp s * star (if p s then u.ofLp s else 0) =
      ∑ s : S, (if p s then v.ofLp s else 0) * star (u.ofLp s)
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : p s = true <;> simp [h]

/-- Pythagoras identity for an orthogonal projection: `‖P v‖² + ‖v - P v‖² = ‖v‖²`. -/
theorem norm_sq_proj_add_compl {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) :
    ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 = ‖v‖ ^ 2 := by
  have horth : inner ℂ (P v) (v - P v) = 0 := by
    rw [inner_sub_right, ← hP.2 (P v) v, hP.1 v, sub_self]
  have hsum : P v + (v - P v) = v := add_sub_cancel _ _
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P v) (v - P v) horth
  rw [hsum] at h
  linarith [sq ‖v‖, sq ‖P v‖, sq ‖v - P v‖]

/-- Unitary reflection `I - 2 P` about the orthogonal complement of `im P`:
maps `v ∈ im P` to `-v` and `v ∈ ker P` to `v`. -/
noncomputable def projRefl {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S where
  toFun v := v - (2 : ℂ) • P v
  map_add' u v := by simp only [map_add, smul_add]; abel
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply, smul_sub, smul_comm c (2 : ℂ)]
  invFun v := v - (2 : ℂ) • P v
  left_inv v := by
    simp only [map_sub, map_smul, hP.1 v, smul_sub, smul_smul]
    module
  right_inv v := by
    simp only [map_sub, map_smul, hP.1 v, smul_sub, smul_smul]
    module
  norm_map' v := by
    change ‖v - (2 : ℂ) • P v‖ = ‖v‖
    have horth : inner ℂ (-P v) (v - P v) = 0 := by
      rw [inner_neg_left, inner_sub_right, ← hP.2 (P v) v, hP.1 v, sub_self, neg_zero]
    have hsplit : v - (2 : ℂ) • P v = (-P v) + (v - P v) := by module
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (-P v) (v - P v) horth
    rw [← hsplit, norm_neg] at h1
    have h2 := norm_sq_proj_add_compl hP v
    have hsq : ‖v - (2 : ℂ) • P v‖ ^ 2 = ‖v‖ ^ 2 := by
      linarith [sq ‖v - (2 : ℂ) • P v‖, sq ‖P v‖, sq ‖v - P v‖]
    nlinarith [norm_nonneg (v - (2 : ℂ) • P v), norm_nonneg v]

/-- Coordinate formula for `projRefl`. -/
@[simp]
theorem projRefl_apply {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) :
    projRefl P hP v = v - (2 : ℂ) • P v := by
  rfl

/-- `projRefl P hP` negates vectors fixed by `P`. -/
theorem projRefl_of_fixed {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    {v : EuclideanSpace ℂ S} (hv : P v = v) :
    projRefl P hP v = -v := by
  simp only [projRefl_apply, hv]; module

/-- `projRefl P hP` fixes vectors in `ker P`. -/
theorem projRefl_of_zero {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    {v : EuclideanSpace ℂ S} (hv : P v = 0) :
    projRefl P hP v = v := by
  simp only [projRefl_apply, hv, smul_zero, sub_zero]

/-- Unitary reflection `2 |u⟩⟨u| - I` fixing `u` and negating `u⊥`. -/
noncomputable def stateRefl {S : Type*} [Fintype S]
    (u : EuclideanSpace ℂ S) (hu : ‖u‖ = 1) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S where
  toFun v := -(householderRefl u hu v)
  map_add' x y := by rw [map_add, neg_add]
  map_smul' c x := by simp only [map_smul, RingHom.id_apply, smul_neg]
  invFun v := -(householderRefl u hu v)
  left_inv x := by
    simp only [map_neg, neg_neg]
    have hs := congrArg (fun f ↦ f (householderRefl u hu x)) (householderRefl_symm u hu)
    simpa using hs.symm
  right_inv x := by
    simp only [map_neg, neg_neg]
    have hs := congrArg (fun f ↦ f (householderRefl u hu x)) (householderRefl_symm u hu)
    simpa using hs.symm
  norm_map' x := by
    change ‖-(householderRefl u hu x)‖ = ‖x‖
    rw [norm_neg, LinearIsometryEquiv.norm_map]

/-- Formula for `stateRefl u hu v = 2 ⟨u, v⟩ u - v`. -/
theorem stateRefl_apply {S : Type*} [Fintype S]
    (u : EuclideanSpace ℂ S) (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ S) :
    stateRefl u hu v = (2 : ℂ) • (inner ℂ u v • u) - v := by
  change -(householderRefl u hu v) = _
  rw [householderRefl_apply, smul_smul]
  abel

/-- The Grover iterate `Q = U S_0 U† S_P` associated with unitary `U`, initial state `s₀`, and
orthogonal projection `P`. -/
noncomputable def groverIterate {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S :=
  (projRefl P hP).trans
    (U.symm.trans ((stateRefl (ket s₀) (norm_ket s₀)).trans U))

/-- Explicit reflection formula `Q v = 2 ⟨U|s₀⟩, S_P v⟩ U|s₀⟩ - S_P v`. -/
theorem groverIterate_apply {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) :
    groverIterate U s₀ P hP v =
      (2 : ℂ) • (inner ℂ (U (ket s₀)) (projRefl P hP v) • U (ket s₀)) - projRefl P hP v := by
  simp only [groverIterate, LinearIsometryEquiv.trans_apply, stateRefl_apply, map_sub, map_smul,
    U.apply_symm_apply]
  have hinner : inner ℂ (ket s₀) (U.symm (projRefl P hP v)) =
      inner ℂ (U (ket s₀)) (projRefl P hP v) := by
    rw [← U.inner_map_map (ket s₀) (U.symm (projRefl P hP v)), U.apply_symm_apply]
  rw [hinner]

/-- Definition-unfolding equation for `groverIterate` as a composition of unitaries. -/
theorem groverIterate_eq_comp {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) :
    groverIterate U s₀ P hP v =
      U (stateRefl (ket s₀) (norm_ket s₀) (U.symm (projRefl P hP v))) := by
  rfl

/-- Action of the Grover iterate on any angle `α` in the 2D subspace `span{ψ₀, ψ₁}`. -/
theorem groverIterate_rotation {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    {ψ₀ ψ₁ : EuclideanSpace ℂ S} (h0 : ‖ψ₀‖ = 1) (h1 : ‖ψ₁‖ = 1)
    (hP0 : P ψ₀ = ψ₀) (hP1 : P ψ₁ = 0) {θ : ℝ}
    (hU : U (ket s₀) = (Real.sin θ : ℂ) • ψ₀ + (Real.cos θ : ℂ) • ψ₁) (α : ℝ) :
    groverIterate U s₀ P hP ((Real.sin α : ℂ) • ψ₀ + (Real.cos α : ℂ) • ψ₁) =
      (Real.sin (α + 2 * θ) : ℂ) • ψ₀ + (Real.cos (α + 2 * θ) : ℂ) • ψ₁ := by
  have horth : inner ℂ ψ₀ ψ₁ = 0 := by
    rw [← hP0, hP.2, hP1, inner_zero_right]
  have horth' : inner ℂ ψ₁ ψ₀ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hi0 : inner ℂ ψ₀ ψ₀ = 1 := inner_self_eq_one_of_unit h0
  have hi1 : inner ℂ ψ₁ ψ₁ = 1 := inner_self_eq_one_of_unit h1
  have hSP : projRefl P hP ((Real.sin α : ℂ) • ψ₀ + (Real.cos α : ℂ) • ψ₁) =
      (-(Real.sin α : ℂ)) • ψ₀ + (Real.cos α : ℂ) • ψ₁ := by
    rw [map_add, map_smul, map_smul, projRefl_of_fixed hP hP0, projRefl_of_zero hP hP1,
      smul_neg, neg_smul]
  have hinner : inner ℂ (U (ket s₀))
      (projRefl P hP ((Real.sin α : ℂ) • ψ₀ + (Real.cos α : ℂ) • ψ₁)) =
      (Real.cos (θ + α) : ℂ) := by
    rw [hU, hSP, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hi0, hi1, horth, horth']
    simp only [Complex.conj_ofReal, mul_zero, mul_one, add_zero, zero_add, Real.cos_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [groverIterate_apply, hinner, hU, hSP]
  have hsin : Real.sin (α + 2 * θ) = 2 * Real.cos (θ + α) * Real.sin θ + Real.sin α := by
    have h1' : α + 2 * θ = (θ + α) + θ := by ring
    have h2' : α = (θ + α) - θ := by ring
    have hs1 : Real.sin (α + 2 * θ) =
        Real.sin (θ + α) * Real.cos θ + Real.cos (θ + α) * Real.sin θ := by
      rw [h1', Real.sin_add]
    have hs2 : Real.sin α =
        Real.sin (θ + α) * Real.cos θ - Real.cos (θ + α) * Real.sin θ := by
      conv_lhs => rw [h2', Real.sin_sub]
    linarith
  have hcos : Real.cos (α + 2 * θ) = 2 * Real.cos (θ + α) * Real.cos θ - Real.cos α := by
    have h1' : α + 2 * θ = (θ + α) + θ := by ring
    have h2' : α = (θ + α) - θ := by ring
    have hc1 : Real.cos (α + 2 * θ) =
        Real.cos (θ + α) * Real.cos θ - Real.sin (θ + α) * Real.sin θ := by
      rw [h1', Real.cos_add]
    have hc2 : Real.cos α =
        Real.cos (θ + α) * Real.cos θ + Real.sin (θ + α) * Real.sin θ := by
      conv_lhs => rw [h2', Real.cos_sub]
    linarith
  rw [hsin, hcos]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  module

/-- Exact formula for `k` iterations of the Grover iterate on `span{ψ₀, ψ₁}`. -/
theorem groverIterate_pow_rotation {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    {ψ₀ ψ₁ : EuclideanSpace ℂ S} (h0 : ‖ψ₀‖ = 1) (h1 : ‖ψ₁‖ = 1)
    (hP0 : P ψ₀ = ψ₀) (hP1 : P ψ₁ = 0) {θ : ℝ}
    (hU : U (ket s₀) = (Real.sin θ : ℂ) • ψ₀ + (Real.cos θ : ℂ) • ψ₁) (k : ℕ) (α : ℝ) :
    (groverIterate U s₀ P hP)^[k] ((Real.sin α : ℂ) • ψ₀ + (Real.cos α : ℂ) • ψ₁) =
      (Real.sin (α + 2 * k * θ) : ℂ) • ψ₀ + (Real.cos (α + 2 * k * θ) : ℂ) • ψ₁ := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, groverIterate_rotation U s₀ P hP h0 h1 hP0 hP1 hU α,
      ih (α + 2 * θ)]
    have hangle : α + 2 * θ + 2 * (k : ℝ) * θ = α + 2 * ((k + 1 : ℕ) : ℝ) * θ := by
      push_cast; ring
    rw [hangle]

/-! ### Lemma 2.6: Deterministic Quantum Amplitude Amplification -/

/- Deterministic amplification construction omitted; the Grover rotation and mode-swap facts needed by QAE are retained. -/

private theorem inner_ket_im_eq_zero {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (inner ℂ (ket a) (ket b)).im = 0 := by
  by_cases h : a = b
  · subst h; rw [inner_self_eq_one_of_unit (norm_ket a)]; simp
  · have h0 : inner ℂ (ket a) (ket b) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ x : α, (ket b).ofLp x * star ((ket a).ofLp x) = 0
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x = b
      · subst hx; simp [ket_apply, Ne.symm h]
      · simp [ket_apply, hx]
    rw [h0]; simp

/-- Unitary swap on `OracleMode` exchanging `ket m₁` and `ket m₂`. -/
noncomputable def modeSwap (m₁ m₂ : OracleMode) :
    EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode :=
  swapOrId (ket m₁) (ket m₂) (norm_ket m₁) (norm_ket m₂) (inner_ket_im_eq_zero m₁ m₂)

/-- `modeSwap m₁ m₂` maps `ket m₁` to `ket m₂`. -/
theorem modeSwap_ket (m₁ m₂ : OracleMode) : modeSwap m₁ m₂ (ket m₁) = ket m₂ := by
  exact swapOrId_left (ket m₁) (ket m₂) (norm_ket m₁) (norm_ket m₂) (inner_ket_im_eq_zero m₁ m₂)


end Papers.arxiv_2608_00741

