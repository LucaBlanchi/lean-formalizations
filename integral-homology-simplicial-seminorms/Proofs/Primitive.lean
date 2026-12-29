module

public import Proofs.CorrectedLinear

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {E : Type} [Group E] {n : ℕ} {b : C E (n+2)}

theorem d_invariant (hi : invariant b) : invariant (d b) :=
  fun g t => sum_congr rfl fun k _ => congrArg (sign k * ·) (hi g (face t k))

theorem primitive_alt (ha : alt b) : alt (primitive b) := by
  intro t σ
  have hh (i : I) : raw i (treeSum b) (t ∘ σ) = parity σ * raw i (treeSum b) t := by
    unfold raw
    rw [← Function.comp_assoc,← Function.comp_assoc,alt_tree ha,alt_tree ha,mul_sub]
  simp only [primitive,hh,fun i => alt_beta i (alt_tree ha.diff) t σ,← mul_sum,← mul_sub]
  ring

theorem primitive_inv (hi : invariant b) : invariant (primitive b) := by
  intro g t
  have h (i : I) : raw i (treeSum b) (fun k => g*t k) = raw i (treeSum b) t :=
    congrArg₂ (· - ·) (inv_tree hi (g i false) (pr i false ∘ t))
      (inv_tree hi (g i true) (pr i true ∘ t))
  simp only [primitive,h,fun i => inv_beta i (inv_tree (d_invariant hi)) g t]

theorem primitive_vanish (_hn : 1 ≤ n) (ha : alt b) (hi : invariant b)
    {t : Fin (n+2) → Q (Double E)} {i} (ht : inside i t) :
    primitive b t = 0 := by
  have hh (j : I) : raw j (treeSum b) t = 0 := by
    by_cases h : j=i
    · subst j
      unfold raw
      have h' : (pr i false ∘ t) =
          fun k => phase i (t 0) * (pr i true ∘ t) k := by
        funext k
        rw [(ht 0 k).1]
        exact (phase_mul _ _).symm
      rw [h',inv_tree hi,sub_self]
    obtain ⟨x,y,_,_,hne⟩ := avoid_two ([] : List (Fin (n+2))) (by simp)
    have h₀ (s) : treeSum b (pr j s ∘ t) = 0 := by
      by_contra he
      exact hne ((alt_tree ha).no_repeat _ he
        (show (pr j s ∘ t) x = (pr j s ∘ t) y from congrFun ((ht _ _).2 j h) s))
    simp [raw,h₀]
  simp [primitive,hh,fun j => restricted_zero (j := j) (alt_tree ha.diff) ht]

theorem primitive_bound (hn : 1 ≤ n) (ha : alt b) {D R : ℝ} (hd : 0 ≤ D) (hr : 0 ≤ R)
    (hb : ∀ t, |b t| ≤ D) (hc : ∀ t, |d b t| ≤ R) (t) :
    |primitive b t| ≤ D + R/2 := by
  have h₁ := tree_bound (by omega) ha hd hb
  have h₂ := tree_bound (by omega) ha.diff hr hc
  have h (i : I) : |raw i (treeSum b) t| ≤ 2*D :=
    (abs_sub _ _).trans (by linarith [h₁ (pr i false ∘ t),h₁ (pr i true ∘ t)])
  have he (i : I) := beta_bound hn (alt_tree ha.diff).core hr h₂ i t
  unfold primitive
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
  refine (abs_sub _ _).trans ?_
  have h₃ := (abs_sum_le_sum_abs (fun i => raw i (treeSum b) t) univ).trans
    (sum_le_sum (fun i _ => h i))
  have h₄ := (abs_sum_le_sum_abs (fun i => beta i (treeSum (d b)) t) univ).trans
    (sum_le_sum (fun i _ => he i))
  simp only [sum_const,card_univ,nsmul_eq_mul] at h₃ h₄
  norm_num [I] at h₃ h₄
  linarith

end
end ZeroSeminorm.Diagonal
