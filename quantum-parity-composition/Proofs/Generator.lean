module
public import Proofs.Uncovered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A deterministic code of polynomial description meeting every translate of one region and avoiding another. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


open Real

theorem depth {a : ℕ} (u : 0 < a) {p : ℝ} (t : 0 < p) (h : p ≤ 1) :
    ∃ j : ℕ, 4*a ≤ p * 2^j ∧ p * 2^j ≤ 8*a := by
  have v : ∃ j : ℕ, 4*a ≤ p * 2^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (4*a/p) (by norm_num : (1:ℝ)<2)
    exact ⟨j,by rw [mul_comm p];exact ((div_lt_iff₀ t).mp hj).le⟩
  let j := Nat.find v
  have z : 4*a ≤ p * 2^j := Nat.find_spec v
  have k : j ≠ 0 := by
    intro e
    rw [e,pow_zero,mul_one] at z
    linarith [show (1:ℝ) ≤ a by exact_mod_cast u]
  have e : p * 2^(j-1) < 4*a := lt_of_not_ge (Nat.find_min v (show j-1 < j by omega))
  refine ⟨j,z,?_⟩
  rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr k),pow_succ]
  linarith

theorem generate (C H : Finset (Finset A)) (h : ∅ ∉ H) (pH : 0 < #H) {p : ℝ}
    (a : 0 < Fintype.card A) (p₁ : 0 < p) (p₂ : p ≤ 1) (pc : p*N A = (#C:ℝ))
    (thin : 16*Fintype.card A*(#H:ℝ) ≤ p^2*N A) :
    ∃ D E : Finset (Finset A), lin D ∧ #E ≤ Fintype.card A ∧ test D = test E ∧
      p * #D ≤ 8*Fintype.card A ∧ (∀ s ∈ D, s ∉ H) ∧
      ∀ s, ∃ u ∈ D, u ∆ s ∈ C := by
  obtain ⟨j,u,v⟩ := depth a p₁ p₂
  have e : (2:ℝ)^j * #H ≤ p/2*N A := by
    apply le_of_mul_le_mul_left _ p₁
    linarith [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg #H)]
  have l : j ≤ Fintype.card A := by
    have z := mul_le_mul_of_nonneg_right p₂ (show (0:ℝ) ≤ N A by positivity)
    have b := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ #H by exact_mod_cast pH)
      (by positivity : 0 ≤ (2:ℝ)^j)
    have hh : (2:ℝ)^j ≤ N A := by linarith [show (0:ℝ) ≤ N A by positivity]
    unfold N at hh
    push_cast at hh
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh
  obtain ⟨D,⟨g,i,t,E,k,he⟩,s⟩ := build C H h p₂ pc j e
  refine ⟨D,E,g,k.trans l,he,(mul_le_mul_of_nonneg_left (by exact_mod_cast i : (#D:ℝ) ≤ 2^j)
    p₁.le).trans v,t,?_⟩
  have w : (N A:ℝ) < exp (p/2*2^j) := by
    have q : (2:ℝ) < exp 2 := by linarith [Real.add_one_le_exp 2]
    have m := pow_lt_pow_left₀ q (by norm_num) a.ne'
    unfold N
    rw [Nat.cast_pow,Nat.cast_ofNat]
    refine m.trans_le ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]; linarith
  have y : (#(misses D C):ℝ) < 1 := by
    apply s.trans_lt
    rw [neg_div,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul]
    exact lt_of_le_of_lt (by nlinarith [show (0:ℝ) ≤ p*(N A:ℝ) by positivity] :
      (N A:ℝ)*(1-p/2) ≤ N A) w
  have z : #(misses D C) < 1 := by exact_mod_cast y
  intro x
  by_contra! e
  have r : x ∈ misses D C := mem_filter.mpr ⟨mem_univ _,e⟩
  have := card_pos.mpr (show (misses D C).Nonempty from ⟨_,r⟩)
  omega

end Code
end ParityComposition
