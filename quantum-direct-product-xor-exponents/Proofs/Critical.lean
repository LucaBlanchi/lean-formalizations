module

public import Proofs.Slack
public import Proofs.IntegerDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! No slack in the rounded decision budget is required at the threshold. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers Filter Topology
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F d : Vec X} {q n : ℕ} {D : ℝ}

namespace Timed
variable (C : Timed enc F d)
include C

theorem fractional (hf : ∀ x,F x*F x=1) (hD : 0 ≤ D)
    (hd : ∀ x,0 ≤ d x) (hb : ∀ x,d x ≤ D)
    (hq : 0 < q) (hl : (q:ℝ)-1 < D) (hu : D < q) :
    ∃ B : ℝ,0 < B ∧ ∀ᶠ n in atTop,Real.exp (-B*third n) ∈ worstBias enc F D n := by
  obtain ⟨H,hH,hh⟩ := C.several hf hD hd hb hq hu.le
  obtain ⟨K,hK,hs⟩ := reserve hH (sub_pos.mpr hl)
  let p x := C.cheap x q
  obtain ⟨c,hc,hp⟩ := uniform_margin (F:=F) (p:=p) (fun x =>
    C.cheap_pos x (hf x) ((hb x).trans_lt hu) hq)
  refine ⟨c*K+(2*(D+1)+3),by positivity,?_⟩
  filter_upwards [hs,eventually_gt_atTop 0] with n he hn
  obtain ⟨s,L,h₁,h₂,h₃⟩ := he
  have hs' : (sᶜ).card+s.card = n := by simp
  obtain ⟨t,ht,R,f,hR,hR',hf',h⟩ := hh n (sᶜ).card L hn (by omega) h₂
  have h₄ : (((q-1)*s.card+t:ℕ):ℝ) ≤ D*n := by
    have hc' : ((sᶜ).card:ℝ)+s.card = n := by exact_mod_cast hs'
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hq,Nat.cast_one]
    linarith only [ht,h₃,congrArg (D * ·) hc']
  have hu' := (Transition.letters (p:=p) (C.cheap_transition hq) s).times (hf'.select sᶜ)
  refine ⟨_,two_way.mpr (hu'.pad ?_),fun w => ?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h₄,Nat.le_ceil (D*n/2)]
  have he' : 2*R ≤ Real.exp ((2*(D+1)+3)*third n) := by
    refine le_trans ?_ (linear_exp (by positivity) hn)
    rw [Nat.cast_add] at h₄
    linarith [Nat.cast_nonneg (α:=ℝ) ((q-1)*s.card),show (1:ℝ) ≤ n by exact_mod_cast hn]
  rw [signs_split s w F p]
  have h₅ : Real.exp (-(c*K)*third n) ≤ ∏ i ∈ s,F (w i)*p (w i) :=
    (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h₁ hc.le])).trans (margin_prod hp s w)
  have h₆ : Real.exp (-((2*(D+1)+3)*third n)) ≤ (∏ i,F (select sᶜ w i)) * f (select sᶜ w) := by
    rw [Real.exp_neg]
    refine le_trans (one_div_le_one_div_of_le (by positivity) he' |>.trans' (one_div _).symm.le) ?_
    rw [one_div,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [h (select sᶜ w)]
  rw [show -(c*K+(2*(D+1)+3))*third n = -(c*K)*third n + -((2*(D+1)+3)*third n) by ring,Real.exp_add]
  exact mul_le_mul h₅ h₆ (by positivity) ((Real.exp_pos _).le.trans h₅)

theorem at_zero (hf : ∀ x,F x*F x=1) (hb : ∀ x,d x ≤ 0) (n : ℕ) :
    Real.exp (-1*third n) ∈ worstBias enc F 0 n := by
  have h : Transition enc 1 0 (fun w => F (w 0)) := by
    convert read_tick (C.chain 1) 0 using 1
    funext w
    have hh := C.early_zero (w 0) (hf _) (q:=0) (by simpa using hb (w 0)) (by simp [early])
    have he := C.pure_delay _ hh.2 impulse 0
    rw [chain_step]
    change _ = C.output (w 0) impulse 0
    simp [he,impulse]
  have hh := Transition.letters (p:=F) h (univ : Finset (Fin n))
  refine ⟨_,two_way.mpr (hh.pad (by simp)),fun w => ?_⟩
  rw [sign_product hf w]
  apply Real.exp_le_one_iff.mpr
  have hn : 0 ≤ third n := by unfold third;positivity
  linarith

end Timed

theorem critical [Nonempty X] [Fintype A] (hi : Function.Injective enc) (hf : ∀ x,F x*F x=1) :
    ∃ B : ℝ,0 < B ∧ ∀ᶠ n in atTop,
      Real.exp (-B*third n) ∈ worstBias enc F (signedAdv enc F) n := by
  obtain ⟨d,hd,hb,⟨C⟩⟩ := optimal hi hf
  let D := signedAdv enc F
  have hD : 0 ≤ D := adv_nonneg hi hf
  rcases hD.eq_or_lt with h|h
  · change (0:ℝ) = signedAdv enc F at h
    rw [← h] at hb ⊢
    exact ⟨1,one_pos,Eventually.of_forall (C.at_zero hf hb)⟩
  have hq : 0 < ⌈D⌉₊ := Nat.ceil_pos.mpr h
  rcases (Nat.le_ceil D).eq_or_lt with e|e
  · change D = (⌈D⌉₊:ℝ) at e
    obtain ⟨B,hB,he⟩ := C.integer_protocol hf hd hq (fun x => (hb x).trans e.le)
    refine ⟨B,hB,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := he n hn
    rw [← e] at hh
    exact hh
  exact C.fractional hf hD hd hb hq (by linarith [Nat.ceil_lt_add_one hD]) e

end DirectProduct.Clock
