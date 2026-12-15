module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Matrices.QuarticRows

@[expose] public section

namespace Matrices.Quartic
open Finset
noncomputable section

theorem curve_order {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ((s*(2*s+1):ℕ):ℝ) ≤ (1+ε)*((s*(2*s-1):ℕ):ℝ) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (2/ε)
  have hn : (0:ℝ) < s := lt_trans (by positivity) hs
  have hn' : 0 < s := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hn'
  refine ⟨s,hn',?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*s)]
  push_cast
  rw [mul_left_comm (1+ε)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [(div_lt_iff₀ he).mp hs]) hn.le

theorem curve_scale {ε : ℝ} (he : 0 < ε) {M : ℝ} (hM : 1 ≤ M) :
    ∃ s : ℕ, 0 < s ∧ ∃ A : ℝ, 0 < A ∧ ∀ {T : ℝ}, 2 ≤ T →
      54 ≤ A*T^(1+ε) ∧ M*T ≤ A*T^(1+ε) ∧
      ∀ p : ℕ, A*T^(1+ε) < p →
        (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*(M*T)^(s*(2*s+1)) < (p:ℝ)^(s*(2*s-1)) := by
  obtain ⟨s,hs,h⟩ := curve_order he
  let m := s*(2*s-1)
  let d := s*(2*s+1)
  let F : ℝ := Fintype.card (Equiv.Perm (Fin (s+s)))
  let A := 54+M+F*M^d
  have hF : 0 ≤ F*M^d := by unfold F;positivity
  have ha : 54 ≤ A := by unfold A;linarith
  have hA : 1 ≤ A := by linarith
  refine ⟨s,hs,A,by linarith,?_⟩
  intro T ht
  have hy : 1 ≤ T := by linarith
  have hT : T ≤ T^(1+ε) := Real.self_le_rpow_of_one_le hy (by linarith)
  refine ⟨ha.trans (le_mul_of_one_le_right (by linarith) (hy.trans hT)),
    mul_le_mul (show M ≤ A by unfold A;linarith) hT (by linarith) (by linarith),?_⟩
  intro p hp
  have hm : 0 < m := Nat.mul_pos hs (by omega)
  calc
    _ = F*M^d*T^d := by rw [mul_pow,← mul_assoc]
    _ ≤ A^m * (T^(1+ε))^m := by
      refine mul_le_mul ((show F*M^d ≤ A by unfold A;linarith).trans
        (le_self_pow₀ hA hm.ne')) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ T),← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hy h
    _ < _ := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ hp (by positivity) hm.ne'

end
end Matrices.Quartic
