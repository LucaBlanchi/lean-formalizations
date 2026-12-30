module

public import Proofs.HaarReal
public import Proofs.HaarNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

variable {m n : ℕ} {e : OrthonormalBasis (Fin n) ℝ E} {T : Rot E}

theorem raw_quadratic {S : Finset (Fin n)} (h : T ∉ outside (coords e S) B a b)
    {z : Fin n → ℂ} (hz : ∀ i, i ∉ S → z i=0) :
    a*squared z ≤ squared (raw e B T *ᵥ z) ∧ squared (raw e B T *ᵥ z) ≤ b*squared z := by
  let x := fun i => (z i).re
  let y := fun i => (z i).im
  have hx := inside h (embed_mem e (x:=x) (fun i hi => by simp [x,hz i hi]))
  have hy := inside h (embed_mem e (x:=y) (fun i hi => by simp [y,hz i hi]))
  have he : squared z = ‖embed e x‖^2+‖embed e y‖^2 := by
    rw [embed_sq,embed_sq,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rw [raw_squared,he,mul_add,mul_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

variable {F Z : Matrix (Fin m) (Fin n) ℂ}

theorem scale (hf : Normalized F Z) {S : Finset (Fin n)} (ha : 0 < a)
    (h : ∀ i, squared (fun j => Z j i) ∈ Set.Icc a b)
    {x : Fin n → ℂ} (hx : ∀ j, j ∉ S → x j=0) :
    ∃ z : Fin n → ℂ, (∀ j, j ∉ S → z j=0) ∧ F *ᵥ x = Z *ᵥ z ∧
      a*squared z ≤ squared x ∧ squared x ≤ b*squared z := by
  let d := fun i => Real.sqrt (squared fun j => Z j i)
  have hd (i) : 0 < d i := Real.sqrt_pos.mpr (ha.trans_le (h i).1)
  let z := fun i => x i/(d i:ℂ)
  have he (i) : x i = d i*z i :=
    (mul_div_cancel₀ _ (show (d i:ℂ) ≠ 0 by exact_mod_cast (hd i).ne')).symm
  have hs (i) : ‖x i‖^2 = squared (fun j => Z j i)*‖z i‖^2 := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold d
    rw [Real.sq_sqrt (ha.trans_le (h i).1).le]
  refine ⟨z,fun i hi => by simp [z,hx i hi],?_,?_,?_⟩
  · funext i
    simp only [mulVec,dotProduct]
    refine sum_congr rfl fun j _ => ?_
    change F i j*x j = Z i j*z j
    rw [hf.factor,he,mul_assoc]
  · rw [squared,squared,mul_sum]
    exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _)).trans_eq (hs i).symm
  rw [squared,squared,mul_sum]
  exact sum_le_sum fun i _ => (hs i).trans_le (mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _))


end Haar

end ManovaMoments
