module

public import Proofs.Cost.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A short chain for a monic polynomial gives a trial near a fixed center. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset Polynomial

variable {p : ℤ[X]} {a C t x y D : ℕ}

lemma ratio_bounds (hp : p.Monic) (hd : 0 < p.natDegree) (ht : weight p+3 ≤ t) :
    0 < p.eval (tower t:ℤ) ∧ tower t^p.natDegree ≤ 2*input p t ∧
    input p t*tower (t-2) < tower t^p.natDegree*(tower (t-2)+1) ∧
    tower t^p.natDegree*tower (t-2) < input p t*(tower (t-2)+1) := by
  let U := tower (t-2)
  let T := tower t
  have two : 2 ≤ U := tower_big _
  have ep : T = U^4 := by
    unfold T
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ t),tower_add]
    rfl
  have hw : weight p < U := (show weight p < t-2 by omega).trans_le (tower_strict.id_le _)
  obtain ⟨pos,lo,_,hi⟩ := close_input hp hd two ep hw
  refine ⟨pos,lo,hi,?_⟩
  have b := (abs_le.mp (monic_bound hp (show 1 ≤ T from (show 2 ≤ T from tower_big _).trans'
    (by decide)))).1
  have w : weight p * (U+1) < T := by
    rw [ep]
    calc
      _ < U * (U+1) := Nat.mul_lt_mul_of_pos_right hw (by omega)
      _ ≤ U * U^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ U^4 := by rw [←pow_succ'];exact Nat.pow_le_pow_right (by omega) (by decide)
  have ws : (weight p:ℤ) * (U+1:ℤ) * (T:ℤ)^(p.natDegree-1) < (T:ℤ)^p.natDegree := by
    have e : (T:ℤ)^p.natDegree = T*(T:ℤ)^(p.natDegree-1) := by rw [←pow_succ',Nat.sub_add_cancel hd]
    rw [e]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast w)
      (by have := tower_big t;unfold T;positivity)
  change T^p.natDegree * U < (p.eval (T:ℤ)).toNat * (U+1)
  zify
  rw [Int.toNat_of_nonneg pos.le]
  linarith only [ws,mul_le_mul_of_nonneg_right b (by positivity : (0:ℤ) ≤ U+1)]

lemma ratio_down (h : x*y < D*(y+1)) (l : a ≤ y) : x*a < D*(a+1) := by
  by_cases e : x ≤ D
  · have := Nat.mul_le_mul_right a e
    have d : 0 < D := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt h)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have := Nat.mul_le_mul_right (y-a) (show D ≤ x by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at this
  have dl := Nat.mul_le_mul_left D l
  have xl := Nat.mul_le_mul_left x l
  rw [Nat.mul_add,Nat.mul_one] at h ⊢
  omega

def budget (C : ℕ) := 6*(C+1)+1

structure Trial (p : ℤ[X]) (C t : ℕ) (u : ℕ → ℕ) (w : Word) : Prop where
  chain : Chain u (t+C)
  plays : Plays u (t+C) w
  mono : Monotone u
  two : 2 ≤ u 1
  eval : u (t+C) = input p t
  height : weight p + 3 ≤ t
  lower : 1 / (2:ℝ)^(C+1) ≤ scale u (t+C)

variable {u : ℕ → ℕ} {w : Word}

lemma trial_exists (hp : p.Monic) (hd : 0 < p.natDegree) (ht : weight p+3 ≤ t)
    (short : length (input p t) ≤ t+C) :
    ∃ u w, Trial p C t u w := by
  obtain ⟨ep,lo,_⟩ := ratio_bounds hp hd ht
  have le : tower t ≤ 2*input p t := (Nat.le_self_pow hd.ne' _).trans lo
  have big : 1 < input p t := by
    have := tower_mono (by omega : 1 ≤ t)
    change 4 ≤ tower t at this
    omega
  obtain ⟨u,h,e,m,b⟩ := (longer (by omega : 0 < input p t) short).ordered big
  obtain ⟨w,hw⟩ := plays h
  refine ⟨u,w,h,hw,m,b,e,ht,?_⟩
  have l := lg_mono ((by decide : 0 < 2).trans_le (tower_big t)) le
  rw [tower_lg,lg_prod (by decide) (by omega),lg_two] at l
  have a : (2:ℝ) ≤ 2^t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ t)
  rw [scale,e,le_div_iff₀ (by positivity),pow_succ,pow_add]
  have z : 1 / (2^C * (2:ℝ)) * (2^t * 2^C) = 2^t / 2 := by field_simp
  rw [z]
  linarith

lemma Trial.few (h : Trial p C t u w) : rank u (t+C) ≤ budget C :=
  h.chain.linear_few h.lower

lemma Trial.near (h : Trial p C t u w) (hp : p.Monic) (hd : 0 < p.natDegree)
    (ht : a+C+2 ≤ t) : |scale u (t+C) - center p.natDegree C| ≤ radius a C / 4 := by
  obtain ⟨z,_,l,r⟩ := ratio_bounds hp hd h.height
  have i : 0 < input p t := by unfold input;omega
  have q : 0 < tower t^p.natDegree := Nat.pow_pos (lt_of_lt_of_le (by decide) (tower_big _))
  have b := tower_mono (by omega : a+C ≤ t-2)
  rw [scale,h.eval,←center_eq _ _ t,abs_le,neg_le_sub_iff_le_add,←sub_le_iff_le_add']
  exact ⟨close_scale q i (by omega) (ratio_down r b),close_scale i q (by omega) (ratio_down l b)⟩

end AMC.Cost
