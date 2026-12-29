module

public import Proofs.BitMoments

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ p : ℝ} {P : Mat ι}

theorem alternating_four (p : ℝ) (A : Mat ι) (hd : ∀ i, A i i = 0) (hh : Aᴴ = A) :
    Alternating p A 4 = (err p A : ℂ) := by
  have he (b : Bits ι) : trace ((A * mask p b)^4) =
      ∑ i, ∑ j, ∑ k, ∑ l, (A i j*A j k*A k l*A l i)*
      (bit p (b i)*(bit p (b j)*(bit p (b k)*bit p (b l)))) := by
    rw [trace,pow_succ',pow_succ' _ 2,pow_two]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply (M:=A * _),Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply (M:=A * _),Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    simp only [mask,mul_diagonal]
    ring
  simp only [Alternating,he,mean_sum,mean_mul,err,energy,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_sum,Finset.mul_sum,Complex.ofReal_sub,Complex.ofReal_one]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h,hd]
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · rw [bit_quad p i j i j h h,ite_eq_left (by simp)]
      have hij : A j i = conj (A i j) := by
        calc
          _ = Aᴴ j i := by rw [hh]
          _ = _ := rfl
      rw [hij, mul_assoc (A i j * _), Complex.mul_conj,←Complex.sq_norm,Complex.ofReal_pow]
      unfold bernVar
      ring
    · intro l _ hl
      by_cases hl' : l = i
      · simp [hl',hd]
      rw [bit_quad p i j i l h (Ne.symm hl'),ite_eq_right (by simp [Ne.symm hl]),mul_zero]
    · simp
  · intro k _ hk
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : l = i
    · simp [hl,hd]
    rw [bit_quad p i j k l h (Ne.symm hl),ite_eq_right (by simp [Ne.symm hk]),mul_zero]
  · simp

theorem off_star (hf : Flat γ P) : (off γ P)ᴴ = off γ P := by
  simp [off,hf.1]

set_option maxHeartbeats 600000 in
theorem fourth_exact (hf : Flat γ P) (p : ℝ) :
    centered p P 4 - ((Fintype.card ι:ℂ)*γ) * jacobi γ p 4 0 = (err p (off γ P):ℂ) := by
  rw [←mixed_actual hf p 3]
  simp only [mixed_zero,mixed_step hf,mixed_initial hf,mixed_base hf,jacobi,Nat.succ_ne_zero,
    ite_false,ite_true,left_step hf,right_step,(odd_zero hf p).1,(odd_zero hf p).2]
  simp only [alternating_one p _ (off_diag hf),alternating_two p _ (off_diag hf),alternating_three p _ (off_diag hf),alternating_four p _ (off_diag hf) (off_star hf)]
  ring

end ManovaMoments
