module

public import Matrices.PrescribedChart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section
abbrev Csq (a : ℕ) := Matrix (Fin a) (Fin a) ℂ
def complexVol (a : ℕ) : Measure (Csq a) := (volume : Measure (Fin a → Fin a → ℂ))

variable {a : ℕ}

def toRows (M : Csq a) : Rows a := fromCols (M.map Complex.re) (M.map Complex.im)
def realForm (M : Csq a) := center (toRows M)

theorem rows_bijective : Function.Bijective (toRows (a := a)) := by
  constructor
  · intro M N he
    ext i j
    apply Complex.ext
    · exact congrArg (fun H => H i (Sum.inl j)) he
    · exact congrArg (fun H => H i (Sum.inr j)) he
  intro H
  use Matrix.of (fun i j => (H i (Sum.inl j) : ℂ) + H i (Sum.inr j) * Complex.I)
  ext i j
  rcases j with j|j <;> simp [toRows]

theorem rows_preserving (a : ℕ) :
    MeasurePreserving toRows (complexVol a) (rowsVol a) := by
  have he : MeasurePreserving (fun x : Fin a → ℂ => fun i =>
      Complex.measurableEquivRealProd (x i)) :=
    volume_preserving_pi (α' := fun _ => ℂ) (β' := fun _ => ℝ × ℝ)
      (fun _ => Complex.volume_preserving_equiv_real_prod)
  have he' := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin a ⊕ Fin a => ℝ)).comp
      ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin a)).comp he)
  exact volume_preserving_pi (α' := fun _ => Fin a → ℂ)
    (β' := fun _ => Dbl a → ℝ) (fun _ => he')

theorem realForm_mul (M N : Csq a) : realForm (M*N) = realForm M * realForm N := by
  simp only [realForm,center,toRows,toCols₁_fromCols,toCols₂_fromCols,
    fromBlocks_multiply,Matrix.neg_mul,Matrix.mul_neg]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [Matrix.mul_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Finset.sum_sub_distrib,Finset.sum_add_distrib] <;> ring

theorem realForm_det (M : Csq a) :
    (realForm M).det = ‖M.det‖^2 := by
  let A := (M.map Complex.re).map Complex.ofReal
  let B := (M.map Complex.im).map Complex.ofReal
  let I := Complex.I
  have he : (realForm M).map Complex.ofReal = fromBlocks A B (-B) A := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [realForm,center,toRows,A,B]
  have hm : A + I • B = M := by
    ext i j; apply Complex.ext <;> simp [A,B,I]
  have hn : A - I • B = M.map conj := by
    ext i j; apply Complex.ext <;> simp [A,B,I]
  let L : Matrix (Dbl a) (Dbl a) ℂ := fromBlocks 1 0 (I • (1 : Csq a)) 1
  have hl : L.det = 1 := by unfold L;rw [det_fromBlocks_zero₁₂,det_one,mul_one]
  have hi : I * I = -1 := Complex.I_mul_I
  have ht : (realForm M).map Complex.ofReal * L =
      L * fromBlocks M B 0 (M.map conj) := by
    rw [he]
    trans L * fromBlocks (A + I • B) B 0 (A - I • B)
    · simp [L,fromBlocks_multiply,smul_add,smul_smul,
        hi,sub_eq_add_neg,add_comm]
    rw [hm,hn]
  have hd := congrArg Matrix.det ht
  rw [det_mul,hl,mul_one,det_mul,hl,one_mul,det_fromBlocks_zero₂₁] at hd
  apply Complex.ofReal_injective
  have ho : ((realForm M).det : ℂ) = ((realForm M).map Complex.ofReal).det :=
    Complex.ofRealHom.map_det _
  have hmd : (M.map conj).det = conj M.det := ((starRingEnd ℂ).map_det M).symm
  rw [ho,hd,hmd,Complex.mul_conj,Complex.sq_norm]

end
end Matrices.Prescribed
