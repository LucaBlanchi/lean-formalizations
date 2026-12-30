module

public import Proofs.Aggregate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def traceDefect (γ : ℝ) (F : Matrix κ ι ℂ) := ∑ i, |lambdas F i - γ⁻¹|

theorem root_distance (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x-1)^2 ≤ |x-1| ∧ |x-1| = |Real.sqrt x-1| * (Real.sqrt x+1) := by
  have hh : x-1 = (Real.sqrt x-1)*(Real.sqrt x+1) := by nlinarith [Real.sq_sqrt hx]
  have hw := Real.sqrt_nonneg x
  have ha : |Real.sqrt x-1| ≤ Real.sqrt x+1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [hh,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt x+1)]
  exact ⟨by rw [←sq_abs,sq];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _),rfl⟩

omit [DecidableEq ι] in
theorem trace_bound (F : Matrix κ ι ℂ) (γ : ℝ) (hg : 0 < γ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ*F) = Fintype.card ι) :
    deviation γ F ≤ γ*traceDefect γ F ∧
      (γ*traceDefect γ F)^2 ≤ 4*Fintype.card κ*deviation γ F := by
  let x (i : κ) := γ*lambdas F i
  have hx (i) : 0 ≤ x i := mul_nonneg hg.le ((posSemidef_self_mul_conjTranspose F).eigenvalues_nonneg i)
  have heq : γ*traceDefect γ F = ∑ i, |x i-1| := by
    rw [traceDefect,mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [←abs_of_pos hg,←abs_mul,abs_of_pos hg,mul_sub,mul_inv_cancel₀ hg.ne']
  rw [heq]
  refine ⟨sum_le_sum fun i _ => (root_distance _ (hx i)).1,?_⟩
  let a := fun i => |Real.sqrt (x i)-1|
  let b := fun i => Real.sqrt (x i)+1
  have hh : ∑ i, |x i-1| = ∑ i, a i*b i :=
    sum_congr rfl fun i _ => (root_distance _ (hx i)).2
  have ha : ∑ i, a i^2 = deviation γ F := by simp [a,x,deviation]
  have hb : ∑ i, b i^2 ≤ 4*Fintype.card κ := by
    calc
      _ ≤ ∑ i, (2*x i+2) := sum_le_sum fun i _ => by
        unfold b;nlinarith [sq_nonneg (Real.sqrt (x i)-1),Real.sq_sqrt (hx i)]
      _ ≤ _ := by
        simp only [x,sum_add_distrib,←mul_sum,spectrum_sum,he,sum_const,card_univ,nsmul_eq_mul,hγ]
        linarith
  rw [hh,←ha,mul_comm (4*(Fintype.card κ:ℝ))]
  exact (sum_mul_sq_le_sq_mul_sq univ a b).trans
    (mul_le_mul_of_nonneg_left hb (sum_nonneg fun _ _ => sq_nonneg _))

end ManovaMoments
