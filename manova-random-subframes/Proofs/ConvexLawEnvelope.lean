module

public import Proofs.ConvexLawErasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable [Nonempty ι] [Nonempty κ] {m : Option ℕ} {e : ℝ} (hv : Valid (Fintype.card ι) p m)

def offset (ρ : ℝ) (n : ℕ) := 24*(1+ρ)/(n:ℝ)
def defect (γ : ℝ) (V : Matrix κ ι ℂ) := (diagCost (Vᴴ*V) γ + offFourth (Vᴴ*V)) / Fintype.card ι

include hv

omit [Nonempty κ] in
theorem Valid.transfer (F : Matrix κ ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι) (hr : 0 < ρ) :
    |obs p m F (kernel ρ) - (1-p + p * erasure p (((Real.sqrt ρ:ℝ):ℂ) • F))| ≤
      offset ρ (Fintype.card ι) := by
  have hp := hv.hp
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  cases m with
  | none => rw [independent F hp hr.le,sub_self,abs_zero,offset];positivity
  | some k =>
    have hk := hv.count k rfl
    have hh := uniform_trace _ hp hv.hq hk (scaled_energy F _ hr.le he)
    rw [fixed F hp hv.hq hk hr.le,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos hp,
      abs_sub_comm,offset,le_div_iff₀ hn]
    rw [le_div_iff₀ hp] at hh
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

theorem Valid.lower (F : Matrix κ ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι)
    (hg : 0 < γ) (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) (hr : 0 < ρ)
    (hb : Benchmark γ p ρ e) :
    1-p*e - offset ρ (Fintype.card ι) ≤ obs p m F (kernel ρ) := by
  have hh := mmse _ hv.hp hv.hq hg hr hγ (scaled_energy F _ hr.le he) hb
  linarith only [(abs_le.mp (hv.transfer F he hr)).1,mul_le_mul_of_nonneg_left hh hv.hp.le]

omit [Nonempty κ] in
theorem Valid.upperIf (F : Matrix κ ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι)
    (hr : 0 < ρ) (K : ℝ)
    (hh : Fintype.card ι * (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) ≤ K) :
    obs p m F (kernel ρ) ≤ 1-p*e + p*(K/Fintype.card ι) + offset ρ (Fintype.card ι) := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  rw [mul_comm] at hh
  linarith only [(abs_le.mp (hv.transfer F he hr)).2,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mpr hh) hv.hp.le]

theorem Valid.upperBase (V : Matrix κ ι ℂ) (hV : V*Vᴴ=1) (hg : 0 < γ) (hg' : γ < 1)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) (hr : 0 < ρ)
    (hb : Benchmark γ p ρ e) :
    obs p m (base γ V) (kernel ρ) ≤ 1-p*e + p*(ρ*upperRate γ p ρ*defect γ V) +
      offset ρ (Fintype.card ι) := by
  let D := diagCost (Vᴴ*V) γ + offFourth (Vᴴ*V)
  have he := base_energy V hV hg hγ
  have hh := upper_compare _ hv.hp hv.hq hg hg' hr hγ he V hV D le_rfl (by
    have ht : (((Real.sqrt ρ:ℝ):ℂ) • base γ V) = ((Real.sqrt (ρ/γ):ℝ):ℂ) • V := by
      rw [base,smul_smul,←Complex.ofReal_mul,←Real.sqrt_mul hr.le,div_eq_mul_inv]
    have hd : 0 ≤ D := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _)
    rw [ht,sub_self,sqm,conjTranspose_zero,Matrix.zero_mul,rt,trace_zero,Complex.zero_re]
    positivity) hb
  simpa only [D,defect,mul_div_assoc] using hv.upperIf _ he hr _ hh

end ConvexLaw

end ManovaMoments
