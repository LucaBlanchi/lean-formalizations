module

public import Proofs.PacketReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A calibrated device implements the XOR phase with a cubic-root overhead. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F : Vec X}
  {L T n : ℕ} {d ε : ℝ} (C : Timed enc F (fun _ => d))

omit [Fintype X] in
theorem sign_product (hf : ∀ i,F i*F i=1) (w : Word X n) :
    (∏ i,F (w i))*(∏ i,F (w i))=1 := by rw [←prod_mul_distrib];simp [hf]

omit [Fintype X] in
theorem abs_of_sign {x : ℝ} (h : x*x=1) : |x|=1 := by
  rw [← Real.sqrt_sq_eq_abs,sq,h,Real.sqrt_one]

theorem Timed.delay_error (hf : ∀ x,F x*F x=1) (hL : 0 < L)
    (hd : 0 ≤ d) (hd' : d ≤ L) (w : Word X n) :
    size T ((C.chain n).output w (packet L 0) -
      (∏ i,F (w i)) • packet L ⌊(n:ℝ)*d⌋₊) ≤
      ((n:ℝ)*C.constant/(L:ℝ)^3 + 3*B 1/L)*Real.sqrt L := by
  let m := ⌊(n:ℝ)*d⌋₊
  let b := n*d-m
  have hb : 0 ≤ b := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hb' : b ≤ 1 := by unfold b m;linarith [Nat.lt_floor_add_one (n*d)]
  have he := C.cascade_bound (T:=T) (fun x => abs_of_sign (hf x)) hL
    (fun _ => hd) (fun _ => hd') w (le_refl 0) (c:=1) (by simp) (packet L 0)
  simp only [one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,zero_add,one_smul,
    sub_self] at he
  have hz : size T 0 = 0 := by simp [size,mag,samples,dot]
  rw [hz,zero_add] at he
  have hs := shift_dist (T:=T) hL (Nat.cast_nonneg (α:=ℝ) m) hb
    (hb'.trans (by exact_mod_cast hL))
  rw [show (m:ℝ)+b=n*d by unfold b;ring] at hs
  refine (size_triangle _ _ _).trans (add_le_add he
    (le_trans (size_sign T _ _ (abs_of_sign (sign_product hf w))).le hs) |>.trans ?_)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (by positivity)) (B_pos _).le)
    (by positivity : 0 ≤ 3 * Real.sqrt L))).trans ?_
  unfold tickCost
  exact le_of_eq (by ring)

theorem Timed.packet_protocol (hf : ∀ x,F x*F x=1) (hL : 0 < L)
    (hd : 0 ≤ d) (hd' : d ≤ L) (hT : ⌊(n:ℝ)*d⌋₊ + 6*L ≤ T)
    (hε : 0 < ε) (he : n*C.constant/(L:ℝ)^3 + 3*B 1/L ≤ ε) :
    ∃ f,Transition enc n (T-1) f ∧ ∀ x,1-ε ≤ (∏ i,F (x i))*f x := by
  let p := size T (packet L 0)
  have hl : Real.sqrt L ≤ p := by
    unfold p size mag
    rw [samples_power]
    exact Real.sqrt_le_sqrt (packet_lower hL (by omega))
  have hp := lt_of_lt_of_le (by positivity : 0 < Real.sqrt L) hl
  have hp' : p^2 = power T (packet L 0) := size_sq T _
  have hn : p⁻¹*p⁻¹*power T (packet L 0) = 1 := by rw [←hp'];field_simp
  let u := packet L ⌊(n:ℝ)*d⌋₊
  have hu : dot (samples T u) (samples T u) = p^2 :=
    (samples_power T _).trans ((shift_norm hL hT).trans hp'.symm)
  have hb : dot (p⁻¹ • samples T u) (p⁻¹ • samples T u) = 1 := by
    rw [dot_scale,scale_right,←mul_assoc,hu,hp',hn]
  refine ⟨_,transition (C.chain n) hn _ hb,fun w => dot_readout hp hu (sign_product hf w) ?_⟩
  exact (C.delay_error hf hL hd hd' w).trans
    (mul_le_mul he hl (Real.sqrt_nonneg _) hε.le)

def third (n : ℕ) := (n:ℝ)^((1:ℝ)/3)

theorem third_cube (n : ℕ) : third n ^ 3 = n := by
  unfold third
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem third_ge (hn : 0 < n) : 1 ≤ third n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

include C in
theorem Timed.protocol (hf : ∀ x,F x*F x=1) (hd : 0 ≤ d) (hε : 0 < ε) :
    ∃ K : ℝ,0 < K ∧ ∀ n : ℕ,0 < n → ∃ t : ℕ,(t:ℝ) ≤ d*n + K*third n ∧
      ∃ f,Transition enc n t f ∧ ∀ x,1-ε ≤ (∏ i,F (x i))*f x := by
  let H := 1+d+(C.constant+3*B 1)/ε
  have hc := C.constant_pos
  have hb := B_pos 1
  have hH : 1 ≤ H := by unfold H;linarith [show 0 ≤ (C.constant+3*B 1)/ε by positivity]
  have hH' : 0 < H := by linarith
  refine ⟨6*(H+1),by positivity,fun n hn => ?_⟩
  let L := ⌈H*third n⌉₊
  have h₁ := third_ge hn
  have h₂ : H*third n ≤ L := Nat.le_ceil _
  have h₃ : H ≤ L := (le_mul_of_one_le_right hH'.le h₁).trans h₂
  have h₄ : (L:ℝ) < H*third n+1 := Nat.ceil_lt_add_one (by positivity)
  have hL : 0 < L := by exact_mod_cast (hH'.trans_le h₃)
  have hd' : d ≤ L := le_trans (by unfold H;linarith [show 0 ≤ (C.constant+3*B 1)/ε by positivity]) h₃
  have hpow : H * n ≤ (L:ℝ)^3 := by
    have hu := pow_le_pow_left₀ (by positivity) h₂ 3
    rw [mul_pow,third_cube] at hu
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hH (by decide : 3 ≠ 0)) (Nat.cast_nonneg _)).trans hu
  have he : n*C.constant/(L:ℝ)^3 + 3*B 1/L ≤ ε := by
    have hl : n*C.constant/(L:ℝ)^3 ≤ C.constant/H := by
      rw [div_le_div_iff₀ (by positivity) hH']
      exact le_trans (le_of_eq (by ring : n*C.constant*H = C.constant*(H*n)))
        (mul_le_mul_of_nonneg_left hpow hc.le)
    refine (add_le_add hl (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*B 1) hH' h₃)).trans ?_
    rw [←add_div,div_le_iff₀ hH',show H = 1+d+(C.constant+3*B 1)/ε from rfl,
      mul_add,mul_div_cancel₀ _ hε.ne']
    linarith [show 0 ≤ ε*(1+d) by positivity]
  let T := ⌊(n:ℝ)*d⌋₊ + 6*L
  refine ⟨T-1,?_,C.packet_protocol hf hL hd hd' le_rfl hε he⟩
  refine (Nat.cast_le.mpr (Nat.sub_le T 1)).trans ?_
  unfold T
  push_cast
  linarith only [h₁,h₄,Nat.floor_le (show 0 ≤ (n:ℝ)*d by positivity)]

end DirectProduct.Clock
