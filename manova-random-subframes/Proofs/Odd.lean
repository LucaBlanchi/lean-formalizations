module

public import Proofs.Compress
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ p : ℝ} {P : Mat ι}

def leftOdd (γ p : ℝ) (P : Mat ι) (k : ℕ) :=
  mean p (fun b => odd (off γ P) (mask p b) k)
def rightOdd (γ p : ℝ) (P : Mat ι) (k : ℕ) :=
  mean p (fun b => odd (mask p b) (off γ P) k)

theorem odd_zero (hf : Flat γ P) (p : ℝ) :
    leftOdd γ p P 0 = 0 ∧ rightOdd γ p P 0 = 0 := by
  constructor
  · simp [leftOdd,odd,mean_const,trace,off_diag hf]
  simp [rightOdd,odd,trace,mask,mean_sum,mean_bit]

theorem left_step (hf : Flat γ P) (p : ℝ) (k : ℕ) :
    leftOdd γ p P (k+1) = skew γ * Alternating p (off γ P) (k+1) + bernVar γ * rightOdd γ p P k := by
  simp only [leftOdd,rightOdd,Alternating,odd_step _ _ _ _ _ (off_sq hf),mean_add,mean_mul]

theorem right_step (γ p : ℝ) (P : Mat ι) (k : ℕ) :
    rightOdd γ p P (k+1) = skew p * Alternating p (off γ P) (k+1) + bernVar p * leftOdd γ p P k := by
  unfold rightOdd leftOdd Alternating
  simp only [odd_step _ _ _ _ _ (mask_sq p _),mean_add,mean_mul,rev_trace (mask p _) (off γ P)]

theorem mixed_base (hf : Flat γ P) (p : ℝ) (k : ℕ) :
    mixed γ p P 0 (k+1) = Alternating p (off γ P) (k+1) + (γ:ℂ)*rightOdd γ p P k := by
  unfold mixed Alternating rightOdd
  rw [←mean_mul,←mean_add]
  congr 1
  funext b
  rw [pow_zero,mul_one,sectionWord,trace_mul_comm _ P,←Matrix.mul_assoc,←Matrix.mul_assoc,hf.2.1]
  nth_rw 1 [show P = off γ P + (γ:ℂ) • (1:Mat ι) from (sub_add_cancel _ _).symm]
  rw [add_mul,add_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,trace_add,trace_smul,
    smul_eq_mul,←pow_succ',odd]

theorem mixed_actual (hf : Flat γ P) (p : ℝ) (r : ℕ) :
    mixed γ p P (r+1) 0 = centered p P (r+1) := by
  unfold mixed centered Alternating
  congr 1
  funext b
  rw [sectionWord,trace_mul_comm,pow_succ,Matrix.mul_assoc _ (mask p b * P),Matrix.mul_assoc _ P P,
    hf.2.1,←pow_succ,rev_trace]

theorem norm_one_mul {x y : ℂ} (h : ‖x‖ ≤ 1) : ‖x*y‖ ≤ ‖y‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem two_errors {x y u v : ℂ} {M : ℝ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖u*x+v*y‖ ≤ 2*M :=
  (norm_add_le _ _).trans ((add_le_add ((norm_one_mul hu).trans hx)
    ((norm_one_mul hv).trans hy)).trans (by linarith))

def err (p : ℝ) (A : Mat ι) := (p*(1-p))^2 * energy A

omit [DecidableEq ι] in
theorem err_pos (p : ℝ) (A : Mat ι) : 0 ≤ err p A :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)

theorem odd_bound (hf : Flat γ P) (hg : Density γ) (hp : Density p) (k : ℕ) :
    ‖leftOdd γ p P k‖ ≤ 100^k*err p (off γ P) ∧ ‖rightOdd γ p P k‖ ≤ 100^k*err p (off γ P) := by
  induction k with
  | zero => simp [ (odd_zero hf p).1,(odd_zero hf p).2,err_pos]
  | succ k ih =>
    rw [left_step hf,right_step,pow_succ]
    have hx := alternating_bound hp (off_bound hf hg) (off_diag hf) k
    have hu : 2*(100^k*err p (off γ P)) ≤ 100^k * 100 * err p (off γ P) := by
      have := mul_nonneg (by positivity : 0 ≤ (100:ℝ)^k) (err_pos p (off γ P))
      linarith
    exact ⟨(two_errors hg.sl hg.vr hx ih.2).trans hu,(two_errors hp.sl hp.vr hx ih.1).trans hu⟩

end ManovaMoments
