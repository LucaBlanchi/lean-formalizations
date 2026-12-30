module

public import Proofs.Chernoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparing the center with a window of width about √n avoids a
logarithmic loss at small deviations. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Window
open Finset Code Real
open scoped Classical
variable {n q m : ℕ}

theorem middle_range {A : Type} [Fintype A] {i : A} {s : Finset A}
    (h : s ∈ Even.middle i q) : Fintype.card A - q ≤ #s ∧ #s ≤ q := by
  obtain ⟨_,_,a,b⟩ := mem_filter.mp h
  rw [card_compl] at b
  omega

theorem middle_card (hn : 0 < n) (hq : n ≤ 2*q) :
    (1-2*tail n q)*2^n ≤ 2*(2*q-n+1:ℝ)*n.choose (n/2) := by
  let i : Fin n := ⟨0,hn⟩
  let T := Even.middle i q
  have b : #T ≤ (2*q+1-n)*n.choose (n/2) := by
    have e : Set.MapsTo Finset.card (↑T : Set (Finset (Fin n))) ↑(Icc (n-q) q) := by
      intro s hs
      exact mem_Icc.mpr (by simpa using middle_range (show s ∈ Even.middle i q from hs))
    rw [card_eq_sum_card_fiberwise e]
    have h (k : ℕ) : #{s ∈ T | #s=k} ≤ n.choose (n/2) := by
      have k' : {s ∈ T | #s=k} ⊆ powersetCard k (univ : Finset (Fin n)) :=
        fun s hs => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hs).2⟩
      exact (card_le_card k').trans (by simpa using Nat.choose_le_middle k n)
    have ht := sum_le_sum (s:=Icc (n-q) q) fun k _ => h k
    rw [sum_const,Nat.card_Icc,smul_eq_mul] at ht
    exact ht.trans (Nat.mul_le_mul_right _ (by omega))
  let _ : Nonempty (Fin n) := ⟨i⟩
  have hs : (2:ℝ) * #(Even.half (Fin n)) = 2^n := by
    exact_mod_cast (show 2 * #(Even.half (Fin n)) = 2^n by simpa using Even.half_size (A:=Fin n))
  have hc := Even.count i hq
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  have h : (#T:ℝ) ≤ ((2*q+1:ℕ)-n:ℕ) * (n.choose (n/2):ℝ) := by exact_mod_cast b
  rw [Nat.cast_sub (by omega)] at h
  push_cast at h
  unfold T at h
  rw [←hs];linarith

theorem upper_center_mass (hn : 1 ≤ n) :
    (2:ℝ)^n ≤ 32 * √n * n.choose (n/2) := by
  let q := ⌈(n:ℝ)/2 + √(n*4:ℝ)⌉₊
  have hq : (n:ℝ)/2 + √(n*4:ℝ) ≤ q := Nat.le_ceil _
  have hs : √(n*4:ℝ) = 2*√n := by rw [Real.sqrt_mul (by positivity),show √(4:ℝ)=2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)];norm_num,mul_comm]
  have he : tail n q ≤ 1/4 :=
    (upper_at hn (by norm_num : (0:ℝ) ≤ 4) hq).trans (by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (4:ℝ)]))
  have hm := middle_card hn (show n ≤ 2*q by
    exact_mod_cast (show (n:ℝ) ≤ 2*q by linarith [sqrt_nonneg (n*4:ℝ)]))
  have hl : (q:ℝ) < (n:ℝ)/2 + √(n*4:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have h₁ : 1 ≤ √n := by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have z : 2*(2*q-n+1:ℝ) ≤ 16*√n := by linarith
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^n),
    hm,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) (n.choose (n/2)))]

theorem window_card (hq : n ≤ 2*q) (hm : q+m ≤ n) :
    m*n.choose (q+m) ≤ #(Even.high (Fin n) q) := by
  let T := Even.high (Fin n) q
  have e : Set.MapsTo Finset.card (↑T : Set (Finset (Fin n))) ↑(Ioc q n) := by
    intro s hs
    exact mem_Ioc.mpr ⟨(mem_filter.mp hs).2,by simpa using card_le_univ s⟩
  change _ ≤ #T
  rw [card_eq_sum_card_fiberwise e]
  have h (k : ℕ) (hk : k ∈ Ioc q (q+m)) : n.choose (q+m) ≤ #{s ∈ T | #s=k} := by
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hk
    have k' : powersetCard k (univ : Finset (Fin n)) ⊆ {s ∈ T | #s=k} := by
      intro s hs
      have hs' := (mem_powersetCard.mp hs).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,hs'⟩
    exact (decreasing (by omega) hb).trans (by simpa using card_le_card k')
  have hh := sum_le_sum h
  rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,smul_eq_mul] at hh
  exact hh.trans (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hm)
    (fun _ _ _ => Nat.zero_le _))

end ParityComposition.Window
