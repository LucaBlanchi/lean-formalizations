module

public import Proofs.Coherence
import Mathlib.Tactic.Linarith

/-! A binary decision is equivalent to an amplitude at twice the budget. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A : Type} [Fintype W] [Fintype A] {q r : ℕ} {ε : ℝ} {f : Cube A → Bool}

def swap (W : Type) [Fintype W] : Gate (Bool × W) where
  act :=
    { toFun := fun v i => v (!i.1,i.2)
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  preserve u v := by
    rw [lane_inner,lane_inner u v,Fintype.sum_bool,Fintype.sum_bool,add_comm]
    rfl

theorem swap_twice (v : Vec (Bool × W)) : (swap W).act ((swap W).act v) = v := by
  ext i;simp [swap]

def pair (a b : Vec W) (i : Bool × W) : ℝ := (√2)⁻¹ * (if i.1 then a else b) i.2

theorem pair_norm {a b : Vec W} (ha : inner a a = 1) (hb : inner b b = 1) :
    inner (pair a b) (pair a b) = 1 := by
  rw [lane_inner,Fintype.sum_bool]
  change inner ((√2)⁻¹ • a) ((√2)⁻¹ • a) + inner ((√2)⁻¹ • b) ((√2)⁻¹ • b) = 1
  simp only [scale_left,scale_right,ha,hb,mul_one,← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem pair_swap (a b : Vec W) :
    inner (pair a b) ((swap W).act (pair a b)) = inner b a := by
  rw [lane_inner,Fintype.sum_bool]
  change inner ((√2)⁻¹ • a) ((√2)⁻¹ • b) + inner ((√2)⁻¹ • b) ((√2)⁻¹ • a) = _
  rw [scale_left,scale_right,scale_left,scale_right,symm a b,← mul_assoc,← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)];ring

theorem decision_iff : decision f ε q ↔ amplitude f ε (2*q) := by
  rw [two_mul]
  constructor
  · rintro ⟨W,hw,U,a,M,hU,ha,_,he⟩
    obtain ⟨V,hV,e⟩ := hU.reverse
    refine ⟨W,hw,_,a,a,(hU.free M).append hV,ha,ha,fun x => ?_⟩
    rw [symm a,e,symm];exact he x
  rintro ⟨W,hw,U,a,b,hU,ha,hb,he⟩
  obtain ⟨Y,Z,hY,hZ,e⟩ := hU.split
  obtain ⟨V,hV,ee⟩ := hZ.reverse
  let R (i : Bool) := if i then Y else V
  have hR : ∀ i, Circuit A W q (R i) := by intro i;cases i;exact hV;exact hY
  refine ⟨Bool × W,inferInstance,_,pair a b,swap W,bundled R hR,
    pair_norm ha hb,swap_twice,fun x => ?_⟩
  have eq : bundle R x (pair a b) = pair (Y x a) (V x b) := by
    obtain ⟨G,hG⟩ := hY.gate x
    obtain ⟨H,hH⟩ := hV.gate x
    ext ⟨i,j⟩
    cases i
    · change V x ((√2)⁻¹ • b) j = (√2)⁻¹ * V x b j
      rw [hH,hH,map_smul];rfl
    · change Y x ((√2)⁻¹ • a) j = (√2)⁻¹ * Y x a j
      rw [hG,hG,map_smul];rfl
  rw [eq,pair_swap,ee,← e];exact he x

theorem phase_iff : phase f q ↔ amplitude f 0 q := by
  constructor
  · rintro ⟨W,hw,U,a,b,hU,ha,hb,he⟩
    refine ⟨W,hw,U,a,b,hU,ha,hb,fun x => ?_⟩
    simp [he,hb]
  rintro ⟨W,hw,U,a,b,hU,ha,hb,he⟩
  refine ⟨W,hw,U,a,b,hU,ha,hb,fun x => ?_⟩
  apply sub_eq_zero.mp
  apply definite
  apply le_antisymm _ (pos _)
  rw [sub_left,sub_right,sub_right,hU.norm,ha,scale_right,scale_left,scale_left,scale_right,
    hb,mul_one,sign_mul,symm (U x a) b]
  linarith [he x]

theorem amplitude.mono (h : amplitude f ε q) (hl : q ≤ r) {δ : ℝ} (hd : ε ≤ δ) : amplitude f δ r := by
  obtain ⟨W,hw,U,a,b,hU,ha,hb,he⟩ := h
  exact ⟨W,hw,U,a,b,hU.pad hl,ha,hb,fun x => by linarith [he x]⟩

theorem fair (he : 1/2 ≤ ε) : amplitude f ε q := by
  refine ⟨Bool,inferInstance,_,basis true,basis false,Circuit.start.pad (Nat.zero_le q),
    basis_norm _,basis_norm _,fun x => ?_⟩
  rw [basis_left];simp [basis];linarith

end ParityComposition
