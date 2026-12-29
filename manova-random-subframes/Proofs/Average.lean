module

public import Proofs.Test
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p : ℝ}

def T (p : ℝ) (B : Matrix κ ι ℂ) := ∑ b, (mass p b:ℂ) • W B b
def cross (p : ℝ) (B L : Matrix κ ι ℂ) :=
  ∑ i, E p (fun b => val L (W B (update b i true)) B i)
def rt (X : Mat κ) := (trace X).re

theorem E_sub (p : ℝ) (f g : Bits ι → ℝ) :
    E p (fun b => f b - g b) = E p f - E p g := by
  simp only [E,mul_sub,sum_sub_distrib]

theorem T_psd (hp : Density p) (B : Matrix κ ι ℂ) : PosSemidef (T p B) := by
  exact posSemidef_sum _ fun b _ => (W_pos B b).posSemidef.smul
    (show (0:ℂ) ≤ (mass p b:ℂ) by exact_mod_cast mass_pos hp b)

theorem T_rt (B : Matrix κ ι ℂ) (p : ℝ) (L : Mat κ) :
    rt (L*T p B) = E p (fun b => rt (L*W B b)) := by
  simp [T,rt,Matrix.mul_sum,trace_sum,trace_smul,E,Complex.mul_re]

theorem T_trace_pos [Nonempty κ] (hp : Density p) (B : Matrix κ ι ℂ) : 0 < rt (T p B) := by
  rw [←Matrix.one_mul (T p B),T_rt,E]
  have hw (b : Bits ι) : 0 < rt ((1:Mat κ) * W B b) := by
    rw [Matrix.one_mul,rt];exact (Complex.pos_iff.mp (W_pos B b).trace_pos).1
  obtain ⟨b,hb,hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ b : Bits ι, mass p b ≠ 0 by rw [mass_sum];norm_num)
  exact sum_pos' (fun c _ => mul_nonneg (mass_pos hp c) (hw c).le) ⟨b,hb,mul_pos (lt_of_le_of_ne (mass_pos hp b) (Ne.symm hb')) (hw b)⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem rt_val (L : Matrix κ ι ℂ) (X : Mat κ) :
    rt (Lᴴ*X*L) = ∑ i, val L X L i := by simp [rt,trace,val,coord]

theorem val_T (B L : Matrix κ ι ℂ) (p : ℝ) (i : ι) :
    val L (T p B) L i = E p (fun b => val L (W B b) L i) := by
  simp [val,coord,T,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sum_apply,E,Complex.mul_re]

theorem cross_pos (hp : Density p) (B : Matrix κ ι ℂ) : 0 ≤ cross p B B :=
  sum_nonneg fun i _ => E_pos hp fun b => (val_range B b i).1

theorem cross_le (hp : Density p) (B : Matrix κ ι ℂ) : cross p B B ≤ Fintype.card ι := by
  have he (i : ι) : E p (fun b => val B (W B (update b i true)) B i) ≤ 1 :=
    (E_mono hp (g:=fun _ => 1) (fun b => (val_range B b i).2.le)).trans (E_const ι p _).le
  exact (sum_le_sum (s:=univ) (fun i _ => he i)).trans (by simp)

theorem average_test (hp : Density p) (B L : Matrix κ ι ℂ) (a r : ℝ) :
    2*(a+(1-p)*r)*cross p B L - a^2*cross p B B - (1-p)*r^2*(Fintype.card ι-cross p B B) ≤
      rt (Lᴴ*T p B*L) := by
  let f (i : ι) := E p (fun b => val L (W B (update b i true)) B i)
  let g (i : ι) := E p (fun b => val B (W B (update b i true)) B i)
  have he (i : ι) : 2*(a+(1-p)*r)*f i - a^2*g i - (1-p)*r^2*(1-g i) ≤ val L (T p B) L i := by
    have hu := E_mono hp (fun b => cond_test B L b i p a r hp.2)
    rw [E_sub,E_sub,E_mul,E_mul,E_mul,E_sub,E_const,E_smooth p i (fun b => val L (W B b) L i)] at hu
    rw [val_T];exact hu
  rw [rt_val]
  have hj := sum_le_sum (s:=univ) (fun i _ => he i)
  simp only [sum_sub_distrib,←Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at hj
  exact hj

end ManovaMoments
