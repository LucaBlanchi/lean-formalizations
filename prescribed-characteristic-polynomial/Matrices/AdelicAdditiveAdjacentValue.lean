module

public import Matrices.AdelicAdditiveAdjacent
public import Matrices.AdelicAdditiveUpperProduct

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
local notation "A" => AdeleRing (𝓞 K) K
local notation "U" => blockUnipotent m A
local notation "φ" => algebraMap K A

theorem upperConj_adjacent {R : Type*} [CommRing R] (M : BlockFamily m R)
    (hM : ∀ i j, j < i → M i j = 0) (u : blockUnipotent m R)
    (i j : Fin r) (hj : j.val = i.val+1) :
    upperConj M u i j = M i j - unpackBlock u.val.val i j * M j j +
      M i i * unpackBlock u.val.val i j := by
  have he : Finset.Ioo i j = ∅ := by
    ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
  have hij : i < j := by omega
  have hx : unpackBlock (u⁻¹).val.val i j = -unpackBlock u.val.val i j := by
    have H := block_upper_product_formula (u⁻¹).property.1 u.property.1 hij
    have hh : blockMul (unpackBlock (u⁻¹).val.val) (unpackBlock u.val.val) = blockOne m R := by
      apply flattenBlock_injective
      rw [flattenBlock_mul]
      exact u.val.inv_val
    have hz : blockOne m R i j = 0 := by
      ext x y
      simp [blockOne,unpackBlock,hij.ne]
    rw [hh,hz,he,Finset.sum_empty,add_zero,(u⁻¹).property.2,u.property.2,
      Matrix.one_mul,Matrix.mul_one] at H
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact H.symm)
  rw [(upperConj_recurs M u hM).upper i j hij,blockShift,he,Finset.sum_empty,
    hx,Matrix.neg_mul,Matrix.mul_neg,sub_neg_eq_add,add_zero,sub_eq_add_neg]


def shortFactor (N : BlockFamily m K) (f : BlockTest m K) (p : UpperPair r)
    (x : RectAdelic K (m p.val.1) (m p.val.2)) :=
  if p.val.2.val=p.val.1.val+1 then
    f p.val.1 p.val.2 ((N p.val.1 p.val.2).map φ - x * (N p.val.2 p.val.2).map φ +
      (N p.val.1 p.val.1).map φ * x)
  else 1

theorem shortFactor_measurable (N : BlockFamily m K) (f : BlockTest m K)
    (hf : ∀ i j, Measurable (f i j)) (p : UpperPair r) :
    Measurable (shortFactor N f p) := by
  unfold shortFactor
  split_ifs
  · apply (hf _ _).comp
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply]
    exact (measurable_const.sub (Finset.measurable_sum _ fun _ _ =>
      Matrix.measurable_apply.mul measurable_const)).add (Finset.measurable_sum _ fun _ _ =>
      measurable_const.mul Matrix.measurable_apply)
  · exact measurable_const

end
end Matrices.Prescribed
