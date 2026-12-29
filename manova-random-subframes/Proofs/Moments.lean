module

public import Proofs.Odd
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ p : ℝ} {P : Mat ι}

theorem mixed_initial (hf : Flat γ P) (p : ℝ) :
    mixed γ p P 0 0 = (Fintype.card ι:ℂ)*γ := by
  simp [mixed,sectionWord,mean_const,trace,hf.2.2]

theorem mixed_difference (hf : Flat γ P) (hg : Density γ) (hp : Density p) (r k : ℕ) :
    ‖mixed γ p P r k - ((Fintype.card ι:ℂ)*γ) * jacobi γ p r k‖ ≤
      100^k * 102^r * err p (off γ P) := by
  have hn := err_pos p (off γ P)
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => simp [mixed_initial hf,jacobi,hn]
    | succ k =>
      rw [mixed_base hf,jacobi,ite_eq_right (by omega),mul_zero,sub_zero,pow_zero,mul_one,pow_succ]
      have hx := alternating_bound hp (off_bound hf hg) (off_diag hf) k
      have hy := (norm_one_mul hg.norm).trans (odd_bound hf hg hp k).2
      refine (norm_add_le _ _).trans ((add_le_add hx hy).trans ?_)
      change 100^k*err p (off γ P)+_ ≤ _
      linarith [mul_nonneg (by positivity : 0 ≤ (100:ℝ)^k) hn]
  | succ r ih =>
    cases k with
    | zero =>
      rw [mixed_zero,jacobi]
      refine (ih 1).trans ?_
      apply mul_le_mul_of_nonneg_right _ hn
      simp only [pow_zero,pow_succ,one_mul]
      linarith [show 0 ≤ (102:ℝ)^r by positivity]
    | succ k =>
      rw [mixed_step hf,jacobi]
      let e (i : ℕ) := mixed γ p P r i - ((Fintype.card ι:ℂ)*γ) * jacobi γ p r i
      have he : mixed γ p P r (k+2) + mainDiag γ p*mixed γ p P r (k+1) +
          secDiag γ p k*mixed γ p P r k - ((Fintype.card ι:ℂ)*γ) *
          (jacobi γ p r (k+2) + mainDiag γ p * jacobi γ p r (k+1) + secDiag γ p k * jacobi γ p r k) =
          e (k+2)+mainDiag γ p*e (k+1)+secDiag γ p k*e k := by unfold e;ring
      rw [he]
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add (ih (k+2))
          ((norm_one_mul (hg.main hp)).trans (ih (k+1)))))
        ((norm_one_mul (hg.sec hp k)).trans (ih k))).trans ?_)
      simp only [pow_succ]
      linarith [mul_nonneg (by positivity : 0 ≤ (100:ℝ)^k * 102^r) hn]

theorem projected_bound (hf : Flat γ P) (hg : Density γ) (hp : Density p) (r : ℕ) (hr : 1 ≤ r) :
    ‖centered p P r - ((Fintype.card ι:ℂ)*γ) * jacobi γ p r 0‖ ≤
      102^r * ((p*(1-p))^2 * energy (off γ P)) := by
  cases r with
  | zero => omega
  | succ r => simpa only [mixed_actual hf,pow_zero,one_mul,err] using mixed_difference hf hg hp (r+1) 0

end ManovaMoments
