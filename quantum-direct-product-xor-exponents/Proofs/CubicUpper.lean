module

public import Proofs.Schedule
public import Proofs.MajorityDevice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A general sharp fixed-error upper bound without a common delay
assumption, and the sharp complexity of full odd majority. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers Clock Filter Topology
open scoped Classical
variable {X A : Type} [Fintype X] [Fintype A] {enc : X → Cube A} {F d : Vec X} {D : ℝ}

theorem timed_upper (C : Timed enc F d) (hi : Function.Injective enc) (hf : ∀ x,F x*F x=1)
    (hD : 0 < D) (hd : ∀ x,0 ≤ d x) (hb : ∀ x,d x ≤ D) :
    cubicUpper enc F D := by
  intro ε he
  let η := ε/2
  have he' : 0 < η := by unfold η;positivity
  let K := precision D
  have hk : 1 ≤ K := precision_ge hD
  have hK : 0 < K := by linarith
  let M := 2*K + 256*K/η
  have hm : 2*K ≤ M := le_add_of_nonneg_right (by positivity)
  have hM : 0 < M := by linarith
  have hε : 256*K ≤ η*M := by
    unfold M;rw [mul_add,mul_div_cancel₀ _ he'.ne'];linarith [mul_pos he' hK]
  let R := 26*Fintype.card A+1
  let U := (M+1)*R+1
  have hU : 0 < U := by unfold U;positivity
  obtain ⟨H,hH,hw⟩ := widths C hD hU he'
  refine ⟨24*H,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk'
  let L := ⌈third k⌉₊+2
  have hL : 2 ≤ L := by unfold L;omega
  have h₁ := third_ge hk'
  have hl : third k ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold L;omega))
  have hl' : (L:ℝ) ≤ 4*third k := by
    have := Nat.ceil_lt_add_one (show 0 ≤ third k by linarith)
    unfold L;push_cast;linarith
  have h₃ : (k:ℝ) ≤ L^3 := by
    rw [←third_cube k]
    exact pow_le_pow_left₀ (by linarith) hl _
  let r := R*L
  have hr : L ≤ r := Nat.le_mul_of_pos_left L (by unfold R;omega)
  have hr' : 0 < r := by omega
  have ht : 2*((13*Fintype.card A)*L) ≤ r := by
    unfold r R;rw [add_mul];nlinarith
  obtain ⟨S,hS⟩ := slack_sample hi hD hd hb hk' hL h₃ (Nat.cast_le.mpr hr)
  obtain ⟨W,hW,hd',hu',hw',he''⟩ := hw k L (by omega) h₃
  have hu : (M+1)*r+1 ≤ U*L := by
    unfold U r;push_cast;linarith [show (2:ℝ) ≤ L by exact_mod_cast hL]
  have ha := schedule C hf hD hd hb hr' he' hW hd' hu' hu he''
  have hs := slot_le (k:=k) (r:=r) hD hr' (le_refl _)
  have hs' (w : Word X k) : slack D r d w ≤ (slots D k r:ℝ)+1 :=
    (slack_range hd hb (by positivity : 0 < (r:ℝ)) w).2.trans (Nat.lt_floor_add_one _).le
  obtain ⟨f,hf',hm'⟩ := adaptive S (sign_product hf)
    (fun w => (slack_range hd hb (by positivity : 0 < (r:ℝ)) w).1) hs' hS hk hm he' hε ht
    (by omega : r*slots D k r ≤ ⌊D*k⌋₊+6*W) ha
  refine ⟨_,?_,f,hf',fun w => ?_⟩
  · push_cast
    linarith only [Nat.floor_le (show 0 ≤ D*k by positivity),hw',
      mul_le_mul_of_nonneg_left hl' hH.le]
  have he''' := hm' w
  unfold η at he''';linarith

theorem general_upper [Nonempty X] (hi : Function.Injective enc) (hf : ∀ x,F x*F x=1) :
    cubicUpper enc F (signedAdv enc F) := by
  obtain ⟨d,hd,hb,⟨C⟩⟩ := optimal hi hf
  rcases (adv_nonneg hi hf).eq_or_lt with h|h
  · rw [←h] at hb ⊢
    have hz : d = fun _ => 0 := funext fun x => le_antisymm (hb x) (hd x)
    subst d
    intro ε he
    obtain ⟨K,hK,ha⟩ := C.protocol hf (le_refl 0) he
    refine ⟨K,hK,?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact ha k hk
  exact timed_upper C hi hf h hd hb

end DirectProduct.Counting

namespace DirectProduct.Majority
variable {n h : ℕ}

theorem full_cubic (hn : 2*h+1=n) (hh : 0 < h) :
    cubicCost (id : Cube (Fin n) → Cube (Fin n)) sign ((n+1:ℝ)/2) := by
  obtain ⟨d,hd,hb,⟨C⟩⟩ := device hn
  refine cubic_cost (Counting.timed_upper C Function.injective_id sign_sq (by positivity) hd ?_)
    (obstruction hn hh)
  intro x
  have he : (n:ℝ) = 2*h+1 := by exact_mod_cast hn.symm
  linarith [hb x]

end DirectProduct.Majority
