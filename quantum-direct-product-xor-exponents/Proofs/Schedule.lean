module

public import Proofs.GuessedPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scheduling the adaptive readout. Each sample pays for its preparation
and inverse by reducing the guessed delay by an equal or larger amount. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers Clock
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F d : Vec X}
    {L W k r j : ℕ} {D M U ε : ℝ} (C : Timed enc F d)

def slots (D : ℝ) (k r : ℕ) := ⌊D*k/r⌋₊

theorem slot_le (hD : 0 < D) (hr : 0 < r) (hj : j ≤ slots D k r) :
    r*j ≤ ⌊D*k⌋₊ := by
  apply Nat.le_floor
  have he : (j:ℝ) ≤ D*k/r := (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity)] at he
  rw [Nat.cast_mul,mul_comm];exact he

omit [Fintype X] in
theorem slot_close (hD : 0 < D) (hr : 0 < r) (hj : j ≤ slots D k r)
    (w : Word X k) (hm : |slack D r d w - j| ≤ M+1) :
    |(∑ i,d (w i))-((⌊D*k⌋₊-r*j:ℕ):ℝ)| ≤ (M+1)*r+1 := by
  rw [Nat.cast_sub (slot_le hD hr hj),Nat.cast_mul]
  have ht := Nat.floor_le (show 0 ≤ D*k by positivity)
  have he := Nat.lt_floor_add_one (D*k)
  have h : slack D r d w * r = D*k-∑ i,d (w i) := div_mul_cancel₀ _ (by positivity)
  obtain ⟨hl,hu⟩ := abs_le.mp hm
  rw [abs_le]
  constructor <;>linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) r)]

theorem widths (hD : 0 < D) (hU : 0 < U) (hε : 0 < ε) :
    ∃ H : ℝ,0 < H ∧ ∀ k L : ℕ,1 ≤ L → (k:ℝ) ≤ L^3 →
      ∃ W : ℕ,0 < W ∧ D ≤ W ∧ U*L ≤ W ∧ (W:ℝ) ≤ H*L ∧
        k*C.constant/(W:ℝ)^3 + 3*B 1*(U*L)/W ≤ ε := by
  let H := 1+D+U+(C.constant+3*B 1*U)/ε
  have hc := C.constant_pos
  have hb := B_pos 1
  have hp : 0 ≤ (C.constant+3*B 1*U)/ε := by positivity
  have hh : 1 ≤ H := by unfold H;linarith
  have hH : 0 < H := by linarith
  refine ⟨H+1,by positivity,fun k L hL hk => ?_⟩
  let W := ⌈H*L⌉₊
  have h₁ : H*L ≤ W := Nat.le_ceil _
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₂ : H ≤ W := (le_mul_of_one_le_right hH.le hl).trans h₁
  have hW : 0 < W := by exact_mod_cast hH.trans_le h₂
  have h₃ : (W:ℝ) < H*L+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨W,hW,by unfold H at h₂;linarith,?_,by linarith,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by unfold H;linarith : U ≤ H) (by positivity)).trans h₁
  have h₄ : H*k ≤ (W:ℝ)^3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 3)
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hh (by decide : 3 ≠ 0)) hk (by positivity) (by positivity)
  have he : k*C.constant/(W:ℝ)^3 ≤ C.constant/H := by
    rw [div_le_div_iff₀ (by positivity) hH]
    linarith only [mul_le_mul_of_nonneg_left h₄ hc.le]
  have he' : 3*B 1*(U*L)/W ≤ 3*B 1*U/H := by
    rw [div_le_div_iff₀ (by positivity) hH]
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*B 1*U by positivity)]
  refine (add_le_add he he').trans ?_
  rw [←add_div,div_le_iff₀ hH,show H = 1+D+U+(C.constant+3*B 1*U)/ε from rfl,
    mul_add,mul_div_cancel₀ _ hε.ne']
  linarith [show 0 ≤ ε*(1+D+U) by positivity]

include C in
theorem schedule (hf : ∀ x,F x*F x=1) (hD : 0 < D) (hd : ∀ x,0 ≤ d x)
    (hb : ∀ x,d x ≤ D) (hr : 0 < r) (hε : 0 < ε)
    (hw : 0 < W) (hw₁ : D ≤ W) (hw₂ : U ≤ W)
    (hU : (M+1)*r+1 ≤ U) (he : k*C.constant/(W:ℝ)^3 + 3*B 1*U/W ≤ ε) :
    Actions enc (fun x : Word X k => ∏ i,F (x i)) (slack D r d)
      (⌊D*k⌋₊+6*W) r (slots D k r) M ε := by
  intro j hj
  have h := slot_le hD hr hj
  obtain ⟨f,ht,hg⟩ := C.guess hf hw hd (fun x => (hb x).trans hw₁)
    (le_refl (⌊D*k⌋₊-r*j+6*W)) hε hw₂ he
  rw [show ⌊D*k⌋₊+6*W-r*j = ⌊D*k⌋₊-r*j+6*W by omega]
  exact ⟨f,ht,fun x hx => hg x ((slot_close hD hr hj x hx).trans hU)⟩

end DirectProduct.Counting
