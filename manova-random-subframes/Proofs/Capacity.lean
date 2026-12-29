module

public import Proofs.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p γ ρ e : ℝ}

def capacity (p : ℝ) (F : Matrix κ ι ℂ) (x : ℝ) :=
  E p (fun b => logPower F b x) / ((Fintype.card ι:ℝ)*p)
def marginal (p : ℝ) (F : Matrix κ ι ℂ) (x : ℝ) :=
  E p (fun b => gain F b x) / ((Fintype.card ι:ℝ)*p)

theorem capacity_deriv (F : Matrix κ ι ℂ) (p x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (capacity p F) (marginal p F x) x := by
  exact (HasDerivAt.fun_sum (u:=univ) (fun b _ =>
    (power_deriv F b x hx).const_mul (mass p b))).div_const _

theorem capacity_zero (F : Matrix κ ι ℂ) (p : ℝ) : capacity p F 0 = 0 := by
  simp [capacity,logPower,E]

omit [DecidableEq κ] [DecidableEq ι] in
theorem scaled_energy (F : Matrix κ ι ℂ) (x : ℝ) (hx : 0 ≤ x)
    (he : rt (Fᴴ * F) = Fintype.card ι) :
    rt ((((Real.sqrt x:ℝ):ℂ) • F)ᴴ * (((Real.sqrt x:ℝ):ℂ) • F)) = x*Fintype.card ι := by
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,rt_smul,
    rt_smul,he,←mul_assoc,Real.mul_self_sqrt hx]

omit [Fintype κ] in
theorem scaled_ridge (F : Matrix κ ι ℂ) (b : Bits ι) (x : ℝ) (hx : 0 ≤ x) :
    ridge (((Real.sqrt x:ℝ):ℂ) • F) b = 1 + (x:ℂ) • signal F b := by
  have he : ((Real.sqrt x:ℝ):ℂ)*((Real.sqrt x:ℝ):ℂ) = x := by exact_mod_cast Real.mul_self_sqrt hx
  rw [ridge,signal,ridge_product,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]

theorem gain_formula (F : Matrix κ ι ℂ) (b : Bits ι) (x : ℝ) (hx : 0 ≤ x) :
    x*gain F b x = Fintype.card κ - rt (W (((Real.sqrt x:ℝ):ℂ) • F) b) := by
  have h1 : (Fintype.card κ:ℝ) = ∑ _i : κ, (1:ℝ) := by simp
  rw [gain,Finset.mul_sum,W,scaled_ridge _ _ _ hx,spec_inv _ (signal_psd F b) _ hx,h1,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := (signal_psd F b).eigenvalues_nonneg i
  have hn : 0 < 1+x*(signal_psd F b).isHermitian.eigenvalues i := by positivity
  field_simp
  ring

theorem gain_average (F : Matrix κ ι ℂ) (p x : ℝ) (hp : 0 < p) (hx : 0 ≤ x) :
    x * marginal p F x = cross p (((Real.sqrt x:ℝ):ℂ) • F) (((Real.sqrt x:ℝ):ℂ) • F) /
      Fintype.card ι := by
  rw [marginal,←mul_div_assoc,←E_mul]
  simp_rw [gain_formula F _ x hx]
  have h (B : Matrix κ ι ℂ) : E p (fun b => rt (W B b)) = rt (T p B) := by
    simpa only [one_mul] using (T_rt B p 1).symm
  rw [E_sub,E_const,h,←self_trace,mul_comm (Fintype.card ι:ℝ),mul_div_mul_left _ _ hp.ne']

theorem gain_benchmark [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) : ρ * marginal p F ρ ≤ e := by
  have hh := mmse _ hp hq hg hr hγ (scaled_energy F _ hr.le he) hb
  rw [erasure_eq _ hp,←gain_average F p ρ hp hr.le] at hh
  linarith

end ManovaMoments
