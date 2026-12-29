module

public import Proofs.Jacobi
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ p : ℝ} {P : Mat ι}

def sectionWord (γ : ℝ) (P B : Mat ι) : ℕ → Mat ι
  | 0 => P
  | k+1 => P * B * (off γ P * B)^k * P

def mixed (γ p : ℝ) (P : Mat ι) (r k : ℕ) :=
  mean p (fun b => trace (sectionWord γ P (mask p b) k * (mask p b * P)^r))

theorem section_zero (γ : ℝ) (P B : Mat ι) :
    sectionWord γ P B 0 * (B * P) = sectionWord γ P B 1 := by
  simp [sectionWord,Matrix.mul_assoc]

theorem section_short (hf : Flat γ P) (B : Mat ι) (k : ℕ) :
    (γ:ℂ) • (P * (B*off γ P)^k * P) =
      (if k=0 then (γ:ℂ) else bernVar γ) • sectionWord γ P B k := by
  cases k with
  | zero => simp [hf.2.1,sectionWord]
  | succ k =>
    rw [pow_succ,←Matrix.mul_assoc ((B*_)^k) B,rotate,Matrix.mul_assoc P,Matrix.mul_assoc _ (off γ P),
      off_mul hf]
    simp only [sectionWord,bernVar,Nat.succ_ne_zero,ite_false,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]

theorem section_step (hf : Flat γ P) (p : ℝ) (b : Bits ι) (k : ℕ) :
    sectionWord γ P (mask p b) (k+1) * (mask p b * P) =
      sectionWord γ P (mask p b) (k+2) +
      mainDiag γ p • sectionWord γ P (mask p b) (k+1) +
      secDiag γ p k • sectionWord γ P (mask p b) k := by
  let B := mask p b
  let C := P * (B * off γ P)^k
  have he : P * B * (off γ P * B)^k = C * B := by
    simp only [C,Matrix.mul_assoc,rotate]
  have hd : P = off γ P + (γ:ℂ) • (1:Mat ι) := (sub_add_cancel _ _).symm
  have hm : B * P * B = B * off γ P * B + mainDiag γ p • B + ((γ:ℂ)*bernVar p) • (1:Mat ι) := by
    conv => lhs;rw [hd]
    rw [mul_add,add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
    rw [show B * B = _ from mask_sq p b,smul_add,←add_assoc,smul_smul,smul_smul,mainDiag]
  change sectionWord γ P B (k+1) * (B * P) =
    sectionWord γ P B (k+2) + mainDiag γ p • sectionWord γ P B (k+1) +
      secDiag γ p k • sectionWord γ P B k
  rw [sectionWord,he,sectionWord,pow_succ,←Matrix.mul_assoc (P * B),he]
  have hk : secDiag γ p k • sectionWord γ P B k = ((γ:ℂ)*bernVar p) • (C * P) := by
    rw [secDiag,mul_comm,←smul_smul,←section_short hf,smul_smul,mul_comm]
  change _ = C * B * (off γ P * B) * P + mainDiag γ p • (C*B*P) + secDiag γ p k • sectionWord γ P B k
  rw [hk,← Matrix.mul_assoc,Matrix.mul_assoc C B P,Matrix.mul_assoc C (B*P),hm,
    mul_add,mul_add,add_mul,add_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.mul_assoc]

theorem mixed_zero (γ p : ℝ) (P : Mat ι) (r : ℕ) :
    mixed γ p P (r+1) 0 = mixed γ p P r 1 := by
  unfold mixed
  congr 1
  funext b
  rw [pow_succ',←Matrix.mul_assoc,section_zero]

theorem mixed_step (hf : Flat γ P) (p : ℝ) (r k : ℕ) :
    mixed γ p P (r+1) (k+1) = mixed γ p P r (k+2) + mainDiag γ p*mixed γ p P r (k+1)
      + secDiag γ p k * mixed γ p P r k := by
  unfold mixed
  have e (b : Bits ι) : sectionWord γ P (mask p b) (k+1) * (mask p b * P)^(r+1) =
      (sectionWord γ P (mask p b) (k+2) + mainDiag γ p • sectionWord γ P (mask p b) (k+1) +
      secDiag γ p k • sectionWord γ P (mask p b) k) * (mask p b * P)^r := by
    rw [pow_succ',←Matrix.mul_assoc,section_step hf]
  simp only [e,add_mul,trace_add,Matrix.smul_mul,trace_smul,smul_eq_mul,mean_add,mean_mul]

end ManovaMoments
