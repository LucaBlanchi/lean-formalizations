module

public import Proofs.PaleyProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

def proj (Q : Mat ι) := ((1:ℂ)/2) • (1:Mat ι) +
    (Bias.amplitude (Fintype.card ι) (1/2):ℂ) • Q

theorem amp_sq {n : ℕ} (hn : 1<n) :
    0 < Bias.amplitude n (1/2) ∧
    ((n:ℝ)-1)*Bias.amplitude n (1/2)^2 = 1/2*(1-1/2) := by
  have hh : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  rw [Bias.amplitude]
  exact ⟨Real.sqrt_pos.mpr (div_pos (by norm_num) hh),
    by rw [Real.sq_sqrt (div_nonneg (by norm_num) hh.le),mul_div_cancel₀ _ hh.ne']⟩

theorem Conference.projection (h : Conference Q) (hn : 1<Fintype.card ι) : Projection (proj Q) := by
  let c : ℂ := Bias.amplitude (Fintype.card ι) (1/2)
  have he : ((Fintype.card ι:ℂ)-1)*(c*c) = 1/2*(1-1/2) := by
    unfold c;rw [←_root_.sq];simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat] using congrArg Complex.ofReal (amp_sq hn).2
  refine ⟨by simp [proj,conjTranspose_smul,h.herm],?_⟩
  change (((1:ℂ)/2) • (1:Mat ι)+c • Q)*(((1:ℂ)/2) • (1:Mat ι)+c • Q) = _
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,h.sq,smul_smul]
  change _ = ((1:ℂ)/2) • (1:Mat ι)+c • Q
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination ((1:Mat ι) i j)*he

theorem Conference.etf (h : Conference Q) (hn : 1<Fintype.card ι)
    (F : Matrix κ ι ℂ) (hr : ((1/2:ℝ):ℂ) • (F * Fᴴ) = 1) (he : gram (1/2) F = proj Q) :
    Bias.ETF (1/2) F ∧ Bias.phase (1/2) (gram (1/2) F) = Q := by
  have hh := amp_sq hn
  refine ⟨⟨⟨hr,?_⟩,?_⟩,?_⟩
  · intro i
    have hg := congrArg (fun M => M i i) he
    simp [gram,proj,h.diag] at hg
    exact hg
  · intro i j hij
    rw [he,proj,Matrix.add_apply,Matrix.smul_apply,one_apply_ne hij,smul_zero,zero_add,
      Matrix.smul_apply,smul_eq_mul,norm_mul,h.unimod _ _ hij,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hh.1]
    exact hh.2
  have hc : (Bias.amplitude (Fintype.card ι) (1/2):ℂ) ≠ 0 := by exact_mod_cast hh.1.ne'
  rw [he,Bias.phase,off,proj,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem proj_turn {U : Mat ι} (h : U*Uᴴ=1) (Q : Mat ι) :
    proj (U*Q*Uᴴ)=U*proj Q*Uᴴ := by
  rw [proj,proj,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_one,h]


end Paley

end ManovaMoments
