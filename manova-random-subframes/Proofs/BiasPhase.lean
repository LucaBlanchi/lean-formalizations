module

public import Proofs.BiasSampling
public import Proofs.BiasContinue
public import Proofs.TightLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def ETF (γ : ℝ) (F : Matrix κ ι ℂ) : Prop :=
  Tight γ F ∧ ∀ i j, i ≠ j → ((Fintype.card ι:ℝ)-1)*‖gram γ F i j‖^2 = γ*(1-γ)

def amplitude (n : ℕ) (γ : ℝ) := Real.sqrt (γ*(1-γ)/((n:ℝ)-1))

def phase (γ : ℝ) (P : Mat ι) :=
  ((amplitude (Fintype.card ι) γ:ℂ)⁻¹) • off γ P

def square (Q : Mat ι) : Mat ι := of fun i j => Q i j ^ 2 / Fintype.card ι

structure Phases (Q : Mat ι) : Prop where
  herm : Qᴴ=Q
  diag : ∀ i, Q i i=0
  unimod : ∀ i j, i ≠ j → ‖Q i j‖ = 1

structure Frame (γ : ℝ) (P : Mat ι) : Prop where
  flat : Flat γ P
  g : 0 < γ
  gc : γ < 1
  size : 1 < Fintype.card ι
  constant : ∀ i j, i ≠ j → ((Fintype.card ι:ℝ)-1)*‖P i j‖^2 = γ*(1-γ)

omit [DecidableEq ι] in
theorem ETF.frame {F : Matrix κ ι ℂ} (h : ETF γ F) (hg : 0 < γ) (hg' : γ < 1)
    (hn : 1 < Fintype.card ι) : Frame γ (gram γ F) := ⟨h.1.flat,hg,hg',hn,h.2⟩

namespace Frame
variable (h : Frame γ P)
include h
omit [DecidableEq ι] in
theorem large : 1 < (Fintype.card ι:ℝ) := by exact_mod_cast h.size

omit [DecidableEq ι] in
theorem amp : 0 < amplitude (Fintype.card ι) γ :=
  Real.sqrt_pos.mpr (div_pos (mul_pos h.g (sub_pos.mpr h.gc)) (sub_pos.mpr h.large))

theorem off_eq : off γ P = (amplitude (Fintype.card ι) γ:ℂ) • phase γ P := by
  have hc : (amplitude (Fintype.card ι) γ:ℂ) ≠ 0 := by exact_mod_cast h.amp.ne'
  rw [phase,smul_smul,mul_inv_cancel₀ hc,one_smul]

theorem phases : Phases (phase γ P) := by
  refine ⟨?_,fun i => by simp [phase,off_diag h.flat],?_⟩
  · simp [phase,off,h.flat.1]
  intro i j hij
  have hh : amplitude (Fintype.card ι) γ = ‖P i j‖ := by
    have hu := (div_eq_iff (sub_pos.mpr h.large).ne').mpr
      (show γ*(1-γ) = ‖P i j‖^2 * ((Fintype.card ι:ℝ)-1) by rw [mul_comm (‖P i j‖^2),h.constant _ _ hij])
    rw [amplitude,hu,Real.sqrt_sq (norm_nonneg _)]
  rw [phase,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h.amp,off,Matrix.sub_apply,Matrix.smul_apply,one_apply_ne hij,smul_zero,sub_zero,
    ←hh,inv_mul_cancel₀ h.amp.ne']

theorem small_energy : energy (off γ P) ≤ 4 := by
  have hn := h.large
  have ha := h.amp
  have ht (i j : ι) : ‖off γ P i j‖^4 ≤ (amplitude (Fintype.card ι) γ)^4 := by
    by_cases hij : i=j
    · subst j;rw [off_diag h.flat];simp;positivity
    rw [h.off_eq,Matrix.smul_apply,smul_eq_mul,norm_mul,h.phases.unimod _ _ hij,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  refine (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) fun j _ => ht i j)).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hg := mul_pos h.g (sub_pos.mpr h.gc)
  have he : (Fintype.card ι:ℝ)*amplitude (Fintype.card ι) γ ^ 2 ≤ 2 := by
    rw [amplitude,Real.sq_sqrt (div_pos hg (sub_pos.mpr hn)).le,←mul_div_assoc,
      div_le_iff₀ (sub_pos.mpr hn)]
    have hh : γ*(1-γ) ≤ 1 := by nlinarith [sq_nonneg (γ-1/2)]
    have h2 : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast h.size
    linarith only [h2,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]
  linarith only [pow_le_pow_left₀ (by positivity) he 2]
end Frame

namespace Phases
variable {Q : Mat ι} (h : Phases Q)
include h

omit [Fintype ι] [DecidableEq ι] in
theorem adj (i j : ι) : conj (Q i j) = Q j i := congrArg (fun M => M j i) h.herm

omit [Fintype ι] [DecidableEq ι] in
theorem norm_le (i j : ι) : ‖Q i j‖ ≤ 1 := by
  by_cases hij : i=j
  · rw [hij,h.diag,norm_zero];exact zero_le_one
  exact (h.unimod _ _ hij).le

omit [Fintype ι] [DecidableEq ι] in
theorem real_edge {i j : ι} (hij : i ≠ j) : Q i j*Q j i = 1 := by
  rw [←h.adj i j,Complex.mul_conj,←Complex.sq_norm,h.unimod _ _ hij];simp

omit [DecidableEq ι] in
theorem square_hermitian : IsHermitian (square Q) := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp [square,h.adj]

omit [DecidableEq ι] in
theorem square_fro [Nonempty ι] : fro (square Q) ≤ 1 := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hh (i j : ι) : ‖square Q i j‖^2 ≤ (1/(Fintype.card ι:ℝ))^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [square,of_apply,norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (h.norm_le i j)) hn.le
  refine (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) fun j _ => hh i j)).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul];field_simp

end Phases

end Bias

end ManovaMoments
