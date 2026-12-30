module

public import Proofs.GaugeConstants
public import Proofs.LayerBend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive cubic-root correction is necessary even for small average
error. The argument uses finite second differences and a single real limit. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers Filter Topology Clock
open scoped Classical
variable {X A : Type} [Fintype X] [Nonempty X] [Fintype A]
    {enc : X → Cube A} {F : Vec X} {D : ℝ}

theorem obstruction (W : Witness enc F D) :
    ∃ δ γ : ℝ,0 < δ ∧ 0 < γ ∧ ∀ᶠ k in atTop,∀ t : ℕ,(t:ℝ) ≤ D*k+δ*third k →
      ∀ f : Word X k → ℝ,Transition enc k t f → mean F f < 1-γ := by
  obtain ⟨C,P,Q,hC,hP,hQ,hh⟩ := W.asymptotic_comparison
  let M := (2+(D+1)*C)/W.gainFactor
  have hg := W.gainFactor_pos
  have hd := W.dp
  have hc : 0 < C := by linarith
  have hM : 0 < M := by unfold M;positivity
  have hm : M*W.gainFactor = 2+(D+1)*C := div_mul_cancel₀ _ hg.ne'
  obtain ⟨β,hβ,hβ',ha,hb⟩ := choose_scale hM (1+Q*(D+1))
  have hs : ∀ᶠ e in 𝓝[>] (0:ℝ),Real.exp ((D+1)*P*(M*β^2)^2*e) < 1+β^3/8 := by
    have he : Continuous (fun e => Real.exp ((D+1)*P*(M*β^2)^2*e)) := by fun_prop
    exact he.continuousWithinAt.eventually (gt_mem_nhds (by simp;positivity))
  refine ⟨β^2,β^3/8,by positivity,by positivity,?_⟩
  filter_upwards [scale_top.eventually (hh M β hM hβ ha),scale_top.eventually hs,
    eventually_gt_atTop 0] with k hk hs' hk'
  intro t ht f hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := budget_scale hk' hβ hβ' ht
  obtain ⟨hp,hn,hu⟩ := scales hC hP hQ hβ hβ' hm h₁ h₂ h₃ h₄
  have h₅ := (Real.exp_le_exp.mpr hp).trans (exp_gain hβ hβ')
  have h₆ := lt_of_le_of_lt (Real.exp_le_exp.mpr hn) hs'
  have h₇ := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu)
    (show 0 ≤ 2*(M*β^2)^2 by positivity)).trans hb
  linarith only [hk k t f hf,h₅,h₆,h₇]

end DirectProduct.Bend

namespace DirectProduct.Layers
open Filter Clock
variable {b n h : ℕ}

theorem layer_lower (hn : b+2*h=n) (hb : 0 < b) (hh : 0 < h) :
    ∃ δ γ : ℝ,0 < δ ∧ 0 < γ ∧ ∀ᶠ k in atTop,∀ t : ℕ,(t:ℝ) ≤ exponent b h*k+δ*third k →
      ∀ f : Word (Label n h) k → ℝ,Transition code k t f → Bend.mean target f < 1-γ := by
  let _ := layer_nonempty (h:=h) (n:=n) (by omega)
  obtain ⟨W⟩ := layer_bend hn hb hh
  exact Bend.obstruction W

end DirectProduct.Layers
