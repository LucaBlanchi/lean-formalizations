module

public import Proofs.Impulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform one-sided cubic error estimate. The error is charged directly
to the sum of the signed cheap amplitudes on the remaining letters. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock.Timed
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F d : Vec X} {q : ℕ}
  (C : Timed enc F d)

theorem charge (hf : ∀ x,F x*F x=1) (hb : ∀ x,d x ≤ q) :
    ∃ H : ℝ,0 < H ∧ ∀ x,C.price q x ≤ H * (F x*C.cheap x q) := by
  let g (x) := C.price q x / (F x*C.cheap x q)
  have hg (x) : 0 ≤ g x := div_nonneg (C.price_nonneg q x) (C.cheap_nonneg x (hf x) (hb x))
  refine ⟨1+∑ x,g x,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun x _ => hg x),fun x => ?_⟩
  rcases (C.cheap_nonneg x (hf x) (hb x)).eq_or_lt with h|h
  · simp [price,h.symm]
  apply (div_le_iff₀ h).mp
  exact (single_le_sum (f:=g) (fun x _ => hg x) (mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)

def factor (q : ℕ) := 2 * (6*(q:ℝ)+9)^3

theorem taper_raw (hf : ∀ x,F x*F x=1) (hd : ∀ x,0 ≤ d x)
    (hq : 0 < q) (hb : ∀ x,d x ≤ q) (n j : ℕ) :
    ∃ R : ℝ,∃ f,0 < R ∧ R ≤ (q*n+j+1:ℕ) ∧ Transition enc n (q*n+j) f ∧
      ∀ w,1-factor q/(j+1:ℝ)^3*(∑ i,C.price q (w i)) ≤ (∏ i,F (w i)) * f w * R := by
  by_cases h : j+1 < 6*q+6
  · obtain ⟨f,ht,he⟩ := C.impulse_protocol hf hq hb n
    refine ⟨1,f,one_pos,by exact_mod_cast (show 1 ≤ q*n+j+1 by omega),ht.pad (by omega),fun w => ?_⟩
    have hc : 2 ≤ factor q/(j+1:ℝ)^3 := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show j+1 ≤ 6*q+9 by omega)) 3) (by norm_num)
    rw [mul_one]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => C.price_nonneg _ _)) _).trans (he w)
  let L := (j+1)/3
  have hl : 0 < L := by unfold L;omega
  have he : 2*(q:ℝ)+2 ≤ L := by exact_mod_cast (show 2*q+2 ≤ L by unfold L;omega)
  have ht (w : Word X n) : (∑ i,d (w i)) + 3*L ≤ ((q*n+j+1:ℕ):ℝ) := by
    have hs := sum_le_sum (s:=univ) (fun i _ => hb (w i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have h₁ : (3:ℝ)*L ≤ j+1 := by exact_mod_cast (show 3*L ≤ j+1 by unfold L;omega)
    push_cast;linarith
  obtain ⟨R,f,hR,hR',ht',he'⟩ := C.ramp_protocol hf hl hd
    (fun x => by linarith [hb x]) hq hb (by unfold L;omega : 3*L ≤ q*n+j+1) ht
  refine ⟨R,f,hR,hR',ht',fun w => le_trans (sub_le_sub_left ?_ _) (he' w)⟩
  rw [div_eq_mul_inv,mul_comm (∑ i,C.price q (w i))]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => C.price_nonneg _ _)
  rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₁ : (j:ℝ)+1 ≤ 6*L := by exact_mod_cast (show j+1 ≤ 6*L by unfold L;omega)
  have h₂ : (6:ℝ)^3 ≤ factor q := by
    unfold factor
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 6 by norm_num)
      (show (6:ℝ) ≤ 6*q+9 by linarith [Nat.cast_nonneg (α:=ℝ) q]) 3
    linarith
  refine (pow_le_pow_left₀ (by positivity) h₁ 3).trans ?_
  rw [mul_pow];exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem taper (hf : ∀ x,F x*F x=1) (hd : ∀ x,0 ≤ d x)
    (hq : 0 < q) (hb : ∀ x,d x ≤ q) :
    ∃ K : ℝ,0 < K ∧ ∀ n j : ℕ,∃ R : ℝ,∃ f,0 < R ∧ R ≤ (q*n+j+1:ℕ) ∧
      Transition enc n (q*n+j) f ∧ ∀ w,
        1-K/(j+1:ℝ)^3*(∑ i,F (w i)*C.cheap (w i) q) ≤ (∏ i,F (w i)) * f w * R := by
  obtain ⟨H,hH,hh⟩ := C.charge hf hb
  have hp : 0 < factor q := by unfold factor;positivity
  refine ⟨factor q*H,mul_pos hp hH,fun n j => ?_⟩
  obtain ⟨R,f,hR,hR',ht,he⟩ := C.taper_raw hf hd hq hb n j
  refine ⟨R,f,hR,hR',ht,fun w => le_trans (sub_le_sub_left ?_ _) (he w)⟩
  rw [mul_div_right_comm,mul_assoc]
  have ht' := sum_le_sum (s:=univ) (fun i _ => hh (w i))
  rw [←mul_sum] at ht'
  exact mul_le_mul_of_nonneg_left ht' (by positivity)

end DirectProduct.Clock.Timed
