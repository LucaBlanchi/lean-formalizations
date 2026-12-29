module

public import Proofs.Alternating
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

def skew (p : ℝ) : ℂ := 1-2*p
def bernVar (p : ℝ) : ℂ := p*(1-p)
def mainDiag (γ p : ℝ) : ℂ := γ*skew p
def secDiag (γ p : ℝ) (k : ℕ) : ℂ := (if k = 0 then (γ:ℂ) else bernVar γ)*bernVar p

/-- Centered MANOVA moments via the Jacobi recurrence. -/
def jacobi (γ p : ℝ) : ℕ → ℕ → ℂ
  | 0,k => if k=0 then 1 else 0
  | r+1,0 => jacobi γ p r 1
  | r+1,k+1 => jacobi γ p r (k+2)+mainDiag γ p*jacobi γ p r (k+1)+secDiag γ p k*jacobi γ p r k

theorem Density.norm {p : ℝ} (h : Density p) : ‖(p:ℂ)‖ ≤ 1 := by
  simp [abs_of_nonneg h.1,h.2]
theorem Density.sl {p : ℝ} (h : Density p) : ‖skew p‖ ≤ 1 := by
  rw [show skew p = ((1-2*p:ℝ):ℂ) by simp [skew],Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
theorem Density.vr {p : ℝ} (h : Density p) : ‖bernVar p‖ ≤ 1 := by
  rw [show bernVar p = ((p*(1-p):ℝ):ℂ) by simp [bernVar],Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h.q]; exact h.le
theorem Density.main {γ p : ℝ} (hg : Density γ) (hp : Density p) : ‖mainDiag γ p‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul hg.norm hp.sl (norm_nonneg _) zero_le_one).trans (by norm_num))
theorem Density.sec {γ p : ℝ} (hg : Density γ) (hp : Density p) (k : ℕ) : ‖secDiag γ p k‖ ≤ 1 := by
  have he : ‖if k=0 then (γ:ℂ) else bernVar γ‖ ≤ 1 := by split;exact hg.norm;exact hg.vr
  exact (norm_mul_le _ _).trans ((mul_le_mul he hp.vr (norm_nonneg _) zero_le_one).trans (by norm_num))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ p : ℝ} {P : Mat ι}

theorem bit_sq (p : ℝ) (x : Bool) : bit p x * bit p x = skew p * bit p x + bernVar p := by
  cases x <;> simp [bit,bernVar,skew] <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem mean_bit (p : ℝ) {κ : Type} [Fintype κ] [DecidableEq κ] (i : κ) :
    mean p (fun b => bit p (b i)) = 0 := by
  have h := ibp p i (fun _ => 1)
  rw [show jump i (fun _ => 1) = fun _ => 0 by ext; simp [jump],mean_const,mul_zero] at h
  simpa using h

theorem mask_sq (p : ℝ) (b : Bits ι) :
    mask p b * mask p b = skew p • mask p b + bernVar p • (1:Mat ι) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [mask,bit_sq]
  simp [mask,diagonal_apply_ne _ h,one_apply_ne h]

theorem off_sq (hf : Flat γ P) :
    off γ P * off γ P = skew γ • off γ P + bernVar γ • (1:Mat ι) := by
  unfold off
  rw [sub_mul,mul_sub,mul_sub,hf.2.1,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul,Matrix.one_mul,smul_sub]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,skew,bernVar]
  ring

theorem off_mul (hf : Flat γ P) : off γ P * P = (1-γ:ℂ) • P := by
  rw [off,sub_mul,hf.2.1,Matrix.smul_mul,Matrix.one_mul,sub_smul,one_smul]

theorem off_diag (hf : Flat γ P) (i : ι) : off γ P i i = 0 := by simp [off,hf.2.2 i]

def odd (A B : Mat ι) (k : ℕ) := trace (A*(B*A)^k)

theorem rotate (A B : Mat ι) (r : ℕ) : (A*B)^r * A = A * (B*A)^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ,pow_succ (B*A),← Matrix.mul_assoc ((A*B)^r) A,
      ih,Matrix.mul_assoc,Matrix.mul_assoc]

theorem rev_trace (A B : Mat ι) (r : ℕ) : trace ((A*B)^r) = trace ((B*A)^r) := by
  cases r with
  | zero => rfl
  | succ r => rw [pow_succ,← Matrix.mul_assoc,rotate,trace_mul_comm,←Matrix.mul_assoc,←pow_succ']

theorem odd_step (A B : Mat ι) (k : ℕ) (u v : ℂ) (ha : A*A = u • A + v • (1:Mat ι)) :
    odd A B (k+1) = u*trace ((A*B)^(k+1)) + v*odd B A k := by
  rw [odd,pow_succ (B*A), ← Matrix.mul_assoc ((B*A)^k) B,rotate, ← Matrix.mul_assoc,
    trace_mul_comm _ A, ← Matrix.mul_assoc,ha,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,trace_add,trace_smul,trace_smul,←Matrix.mul_assoc,←pow_succ',odd]
  rfl

end ManovaMoments
