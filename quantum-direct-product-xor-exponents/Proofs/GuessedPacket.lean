module

public import Proofs.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A packet projected around an approximate rather than exact delay. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F d : Vec X}
    {L T n m : ℕ} {a b R ε : ℝ} (C : Timed enc F d)

theorem shift_close (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : |a-b| ≤ R) (hr : R ≤ L) :
    size T (packet L a - packet L b) ≤ 3 * Real.sqrt L * (B 1 * (R*(L:ℝ)⁻¹)) := by
  have hh (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y-x ≤ R) :
      size T (packet L y - packet L x) ≤ 3 * Real.sqrt L * (B 1 * (R*(L:ℝ)⁻¹)) := by
    have hu := shift_dist (T:=T) hL hx (sub_nonneg.mpr h) (hy.trans hr)
    rw [add_sub_cancel] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hy (by positivity)) (B_pos _).le) (by positivity))
  obtain ⟨hl,hu⟩ := abs_le.mp he
  rcases le_total b a with h|h
  · exact hh _ _ hb h hu
  have hv : size T (packet L a - packet L b) = size T (packet L b - packet L a) := by
    unfold size mag
    rw [samples_power,samples_power];congr 1
    exact sum_congr rfl fun _ _ => by simp [sub_sq_comm]
  rw [hv]
  exact hh _ _ ha h (by linarith)

theorem Timed.guess (hf : ∀ x,F x*F x=1) (hL : 0 < L)
    (hd : ∀ x,0 ≤ d x) (hd' : ∀ x,d x ≤ L) (hT : m + 6*L ≤ T)
    (hε : 0 < ε) (hr : R ≤ L) (he : n*C.constant/(L:ℝ)^3 + 3*B 1*R/L ≤ ε) :
    ∃ f,Transition enc n T f ∧ ∀ x,|(∑ i,d (x i))-m| ≤ R → 1-ε ≤ (∏ i,F (x i))*f x := by
  let p := size T (packet L 0)
  have hl : Real.sqrt L ≤ p := by
    unfold p size mag
    rw [samples_power]
    exact Real.sqrt_le_sqrt (packet_lower hL (by omega))
  have hp := lt_of_lt_of_le (by positivity : 0 < Real.sqrt L) hl
  have hp' : p^2 = power T (packet L 0) := size_sq T _
  have hn : p⁻¹*p⁻¹*power T (packet L 0) = 1 := by rw [←hp'];field_simp
  let u := packet L m
  have hu : dot (samples T u) (samples T u) = p^2 :=
    (samples_power T _).trans ((shift_norm hL hT).trans hp'.symm)
  have hb : dot (p⁻¹ • samples T u) (p⁻¹ • samples T u) = 1 := by
    rw [dot_scale,scale_right,←mul_assoc,hu,hp',hn]
  refine ⟨_,(transition (C.chain n) hn _ hb).pad (Nat.sub_le _ _),
    fun w hw => dot_readout hp hu (sign_product hf w) ?_⟩
  have ht := C.cascade_bound (T:=T) (fun x => abs_of_sign (hf x)) hL
    hd hd' w (le_refl 0) (c:=1) (by simp) (packet L 0)
  simp only [one_mul,zero_add,one_smul,sub_self] at ht
  have hz : size T 0 = 0 := by simp [size,mag,samples,dot]
  rw [hz,zero_add] at ht
  have hs := shift_close (T:=T) hL (sum_nonneg fun _ _ => hd _) (Nat.cast_nonneg (α:=ℝ) m) hw hr
  refine (size_triangle _ _ _).trans (add_le_add ht
    (le_trans (size_sign T _ _ (abs_of_sign (sign_product hf w))).le hs) |>.trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul he hl (Real.sqrt_nonneg _) hε.le)
  unfold tickCost;ring

end DirectProduct.Clock
