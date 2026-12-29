module

public import Proofs.PairStep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem drop_identity (B : Matrix κ ι ℂ) (b : Bits ι) (i j : ι) (hi : b i = true)
    (hj : b j = true) (hne : i≠j) :
    (dropGain B (update b j false) i-dropGain B b i) *
      (hole B b j * hole B (update b j false) i) =
    (dropGain B b i + dropGain B b j)*‖leverage B b i j‖^2 +
      2*(leverage2 B b i j * conj (leverage B b i j)).re := by
  have he := congrArg (fun A : Mat ι => (A i i).re) (lev2_step B b j hj)
  simp only [Matrix.add_apply,Complex.add_re,Matrix.smul_apply,smul_eq_mul,conjTranspose_apply,
    Complex.star_def,Complex.conj_re,single_entry,conj_flip (leverage_star B b) i j,
    Complex.mul_conj,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,sub_zero,add_zero,Complex.normSq_eq_norm_sq] at he
  have hd (c : Bits ι) (k : ι) (hk : c k = true) :
      (leverage2 B c k k).re = dropGain B c k*hole B c k :=
    (div_mul_cancel₀ _ (hole_range B c k hk).1.ne').symm
  rw [hd b i hi,hd b j hj,hd _ _ (show (update b j false) i=true by rw [update_of_ne hne,hi])] at he
  apply mul_left_cancel₀ (hole_range B b j hj).1.ne'
  rw [Complex.mul_re,Complex.conj_re]
  linear_combination he + dropGain B b i * hole B b j * (hole_step B b i j hj).symm

theorem drop_bound (B : Matrix κ ι ℂ) (S : Finset ι) (i j : ι) (hi : i∈S) (hj : j∈S) (hne : i≠j) :
    let b := bitsOf S
    |dropGain B (update b j false) i-dropGain B b i| *
      (hole B b j * hole B (update b j false) i) ≤ pairCost B b i j := by
  let b := bitsOf S
  have ha := (hole_range B b j (bits_mem hj)).1
  have hb := (hole_range B (update b j false) i (by rw [update_of_ne hne];exact bits_mem hi)).1
  dsimp only
  rw [←abs_of_pos (mul_pos ha hb),←abs_mul,drop_identity B b i j (bits_mem hi) (bits_mem hj) hne]
  have hc := drop_range B S i hi
  have hd := drop_range B S j hj
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (add_nonneg hc.1 hd.1),abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := Complex.abs_re_le_norm (leverage2 B (bitsOf S) i j * conj (leverage B (bitsOf S) i j))
  rw [norm_mul,Complex.norm_conj] at he
  unfold pairCost
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add hc.2 hd.2) (sq_nonneg ‖leverage B (bitsOf S) i j‖),
    sq_nonneg (‖leverage2 B (bitsOf S) i j‖ - ‖leverage B (bitsOf S) i j‖)]

theorem log_hole_bound (B : Matrix κ ι ℂ) (b : Bits ι) (i j : ι) (hi : b i = true)
    (hj : b j = true) (hne : i≠j) :
    |-Real.log (hole B (update b j false) i) - -Real.log (hole B b i)| *
      (hole B b j * hole B (update b j false) i) ≤ pairCost B b i j := by
  have ha := (hole_range B b i hi).1
  have hb := (hole_range B b j hj).1
  have hc := (hole_range B (update b j false) i (by rw [update_of_ne hne,hi])).1
  have ht := hole_step B b i j hj
  have hd : hole B (update b j false) i ≤ hole B b i := by
    apply le_of_mul_le_mul_left _ hb
    rw [ht];exact sub_le_self _ (sq_nonneg _)
  rw [neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hc hd)),←Real.log_div ha.ne' hc.ne']
  refine (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos ha hc)) (mul_pos hb hc).le).trans ?_
  rw [←mul_assoc,mul_right_comm,sub_mul,div_mul_cancel₀ _ hc.ne']
  unfold pairCost
  nlinarith [sq_nonneg ‖leverage B b i j‖,sq_nonneg ‖leverage2 B b i j‖]

theorem log_hole_range (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (hi : b i = true) :
    0 ≤ -Real.log (hole B b i) ∧ -Real.log (hole B b i) ≤ strength B i := by
  obtain ⟨ha,hb⟩ := hole_range B b i hi
  refine ⟨neg_nonneg.mpr (Real.log_nonpos ha.le hb),?_⟩
  rw [←Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr ha)).trans ?_
  exact (sub_le_self _ zero_le_one).trans ((inv_le_iff_one_le_mul₀ ha).mpr (by rw [mul_comm];exact hole_weight B b i hi))

end ManovaMoments
