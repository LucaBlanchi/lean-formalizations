module

public import Proofs.ClockBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The supercritical conclusion of Theorem 4, with no symmetry assumption. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers Filter Topology
open scoped Classical
variable {X A : Type} [Fintype X] [Nonempty X] [Fintype A]
  {enc : X → Cube A} {F : Vec X} {r d K ε : ℝ} {n : ℕ}

theorem third_top : Tendsto third atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

theorem third_slack (hd : d < r) (K : ℝ) :
    ∀ᶠ n in atTop,d*n + K*third n ≤ r*n := by
  filter_upwards [third_top.eventually (eventually_ge_atTop (K/(r-d))),eventually_gt_atTop 0]
    with n hn h₀
  have hh := (div_le_iff₀ (sub_pos.mpr hd)).mp hn
  have h₁ := third_ge h₀
  have ht := le_self_pow₀ h₁ (by decide : 2 ≠ 0)
  have he := mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hd.le))) (show 0 ≤ third n by linarith)
  rw [← third_cube n]
  linarith only [he]

omit [Fintype A] [Nonempty X] in
theorem timed_above (C : Timed enc F (fun _ => d)) (hf : ∀ i,F i*F i=1)
    (hd : 0 ≤ d) (hr : d < r) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-ε ∈ worstBias enc F r n := by
  obtain ⟨K,_,hk⟩ := C.protocol hf hd hε
  filter_upwards [third_slack hr K,eventually_gt_atTop 0] with n ht hn
  obtain ⟨t,he,f,hf',hs⟩ := hk n hn
  refine ⟨f,two_way.mpr (hf'.pad ?_),hs⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [he,ht,Nat.le_ceil (r*n/2)]

omit [Fintype X] [Fintype A] in
theorem worst_le_one (hf : ∀ i,F i*F i=1) (r : ℝ) (n : ℕ) :
    ∀ a ∈ worstBias enc F r n,a ≤ 1 := by
  rintro a ⟨f,h,he⟩
  let x := Classical.arbitrary (Word X n)
  refine (he x).trans ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_of_sign (sign_product hf x),one_mul]
  exact (two_way.mp h).bounded _

theorem supercritical (hi : Function.Injective enc) (hf : ∀ i,F i*F i=1)
    (hr : signedAdv enc F < r) :
    Tendsto (fun n => sSup (worstBias enc F r n)) atTop (𝓝 1) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hr
  obtain ⟨C⟩ := calibrated hi hf hd
  have hem (ε : ℝ) (hε : 0 < ε) := timed_above C hf ((adv_nonneg hi hf).trans hd.le) hd' hε
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hem ((1-a)/2) (by linarith)] with n hn
    exact lt_of_lt_of_le (by linarith : a < 1-(1-a)/2) (le_csSup ⟨1,worst_le_one hf r n⟩ hn)
  intro a ha
  filter_upwards [hem 1 one_pos] with n hn
  exact lt_of_le_of_lt (csSup_le ⟨_,hn⟩ (worst_le_one hf r n)) ha

end DirectProduct.Clock
