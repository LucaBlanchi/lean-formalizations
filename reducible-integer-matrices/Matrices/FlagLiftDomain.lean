module

public import Matrices.FlagLiftQR
public import Matrices.FlagDensitySplit
public import Matrices.QRDomain
public import Matrices.LogAbsorption
public import Matrices.FrameBounds

@[expose] public section


namespace Matrices
open Submodule Module Matrix Real
noncomputable section
variable {r n : ℕ}

theorem log_window_sum (t : Fin n → ℝ) {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (ht : ∀ i, -A ≤ t i) (hs : |∑ i, t i| ≤ D) (i : Fin n) :
    |t i| ≤ D + (n+1 : ℝ) * A := by
  have hh : t i + A ≤ ∑ j, (t j + A) :=
    Finset.single_le_sum (f := fun j => t j + A) (fun j _ => by linarith [ht j]) (Finset.mem_univ _)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hh
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
  exact abs_le.mpr ⟨by linarith [ht i],by linarith [(abs_le.mp hs).2]⟩

namespace FlagLifts
variable {d : Fin r → ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (∑ i, flagSizes d i)))}
    {P : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (∑ i, flagSizes d i)))}
    {F : FlagFrames Λ P (flagSizes d)} (L : FlagLifts F)

theorem qr_mem (A : Matrix (Fin (∑ i, flagSizes d i)) (Fin (∑ i, flagSizes d i)) ℝ)
    (hA : ∀ i j, L.y ((orderedBlockIndex (flagSizes d)).symm j) i = A i j)
    {T B D C : ℝ} (hd : |log (|A.det|)| ≤ D) (hc : 0 ≤ C)
    (hl : ∀ i j, -C ≤ F.logs i j)
    (hb : D + ((∑ i, flagSizes d i : ℕ) + 1 : ℝ) * C ≤ B * log T) :
    qrUpper A ∈ flagReductionDomain d T B D := by
  let m := flagSizes d
  obtain ⟨Q,hQ,h⟩ := L.matrix_factorization A hA
  have hq : |Q.det| = 1 := by
    have hh := congrArg Matrix.det hQ
    rw [det_mul, det_transpose, det_one, ← sq] at hh
    rcases sq_eq_one_iff.mp hh with h₁|h₁ <;> simp [h₁]
  have hs : |∑ j, flagLogsJoin m F.logs j| ≤ D := by
    rw [h,det_mul,abs_mul,hq,one_mul,log_abs,chart,flagQRChart,logUnitUpper_det,log_exp] at hd
    exact hd
  have he : qrUpper A = L.chart := by
    rw [h,qrUpper_left_orthogonal _ hQ]
    apply qrUpper_eq (logUnitUpper_upper _ _)
    intro i
    rw [logUnitUpper_diag]
    exact exp_pos _
  rw [he,chart,flagReductionDomain_iff]
  refine ⟨⟨?_,?_,?_⟩,?_,L.cube⟩
  · rw [flag_sum_logs] at hs
    exact hs
  · intro i j
    have hl' : ∀ x, -C ≤ flagLogsJoin m F.logs x := by
      intro x
      obtain ⟨⟨a,b⟩,rfl⟩ := (orderedBlockIndex m).surjective x
      rw [flagLogsJoin_apply]
      exact hl a b
    have hh := log_window_sum _ hc ((abs_nonneg _).trans hd) hl' hs (orderedBlockIndex m ⟨i,j⟩)
    rw [flagLogsJoin_apply] at hh
    exact hh.trans hb
  · intro i a b hab
    change sqrt 3 / 2 * exp (log ‖F.w i a‖) ≤ exp (log ‖F.w i b‖)
    rw [exp_log (norm_pos_iff.mpr ((F.frame i).nz a)),
      exp_log (norm_pos_iff.mpr ((F.frame i).nz b))]
    exact (F.frame i).gap a b hab.symm
  · intro i _ p
    exact (F.frame i).upper _ _ p.property

end FlagLifts

theorem flag_log_budget {K C D : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hD : 0 ≤ D) (n e : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 2 ≤ T →
      D + (n+1 : ℝ) * (log K + log C + n * log 2 + e * log T) ≤ B * log T := by
  have hk := log_nonneg hK
  have hc := log_nonneg hC
  have hl := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  obtain ⟨B,hB,h⟩ := exists_log_budget (D+(n+1:ℝ)*(log K+log C+n*log 2)) ((n+1:ℝ)*e)
    (by positivity) (by positivity)
  exact ⟨B,hB,fun T hT => by linarith [h T hT]⟩

end
end Matrices
