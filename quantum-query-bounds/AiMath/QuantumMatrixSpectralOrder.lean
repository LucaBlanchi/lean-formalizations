module

public import AiMath.QuantumMatrixSpectralDefect

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Positive compression defect forces the entire actual real spectrum
into [-1,1]. -/
theorem hermitian_spectrum_abs_le_one_of_square_defect
    (J : Matrix ι ι ℝ) (hJ : J.IsHermitian) (hdef : (1-J*J).PosSemidef) :
    ∀ x ∈ spectrum ℝ J, |x| ≤ 1 := by
  have hone : cfc (fun _ : ℝ => 1) J = (1 : Matrix ι ι ℝ) := cfc_const_one ℝ J hJ
  have hid : cfc (fun x : ℝ => x) J = J := cfc_id' ℝ J hJ
  have hpoly : cfc (fun x : ℝ => 1-x*x) J = 1-J*J := by
    rw [cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => x*x) J (by fun_prop) (by fun_prop),
      hone, cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) J (by fun_prop) (by fun_prop), hid]
  have hnonneg : 0 ≤ cfc (fun x : ℝ => 1-x*x) J := by rw [hpoly]; exact hdef.nonneg
  have heval := (cfc_nonneg_iff (fun x : ℝ => 1-x*x) J (by fun_prop) hJ).mp hnonneg
  intro x hx
  apply (sq_le_one_iff_abs_le_one x).mp
  have h := heval x hx
  nlinarith

/-- The nonlinear diagonal defect is positive and is bounded above by
the square defect; both assertions are actual matrix PSD statements. -/
theorem hermitian_absolute_defect_order
    (J : Matrix ι ι ℝ) (hJ : J.IsHermitian) (hdef : (1-J*J).PosSemidef) :
    (1-CFC.abs J).PosSemidef ∧ (CFC.abs J-J*J).PosSemidef := by
  have habs : cfc (fun x : ℝ => ‖x‖) J = CFC.abs J := (CFC.abs_eq_cfc_norm J hJ).symm
  have hone : cfc (fun _ : ℝ => 1) J = (1 : Matrix ι ι ℝ) := cfc_const_one ℝ J hJ
  have hid : cfc (fun x : ℝ => x) J = J := cfc_id' ℝ J hJ
  have hsq : cfc (fun x : ℝ => x*x) J = J*J := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) J (by fun_prop) (by fun_prop), hid]
  have hspec := hermitian_spectrum_abs_le_one_of_square_defect J hJ hdef
  have hpos : 0 ≤ cfc (fun x : ℝ => 1-‖x‖) J := by
    apply cfc_nonneg
    intro x hx
    rw [Real.norm_eq_abs]
    exact sub_nonneg.mpr (hspec x hx)
  have hupper : 0 ≤ cfc (fun x : ℝ => ‖x‖-x*x) J := by
    apply cfc_nonneg
    intro x hx
    rw [Real.norm_eq_abs]
    have h := hspec x hx
    have hmul := mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h)
    nlinarith [sq_abs x]
  rw [cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => ‖x‖) J (by fun_prop) (by fun_prop), hone, habs] at hpos
  rw [cfc_sub (fun x : ℝ => ‖x‖) (fun x : ℝ => x*x) J (by fun_prop) (by fun_prop), habs, hsq] at hupper
  constructor
  · exact Matrix.nonneg_iff_posSemidef.mp hpos
  · exact Matrix.nonneg_iff_posSemidef.mp hupper

/-- Exact diagonal domination b_i≤Σ_jX_ij² for the nonlinear defect
of a symmetric block involution, including its nonnegativity. -/
theorem block_absolute_diagonal_defect_bound
    (J : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (X : Matrix ι κ ℝ)
    (hJ : J.IsHermitian)
    (hU : Matrix.fromBlocks J X X.transpose H *
      Matrix.fromBlocks J X X.transpose H = 1) (i : ι) :
    0 ≤ (1-CFC.abs J) i i ∧ (1-CFC.abs J) i i ≤ ∑ j, (X i j)^2 := by
  have hd := (block_involution_defects J H X hU).1
  have hdef : (1-J*J).PosSemidef := by
    rw [hd]
    simpa using Matrix.posSemidef_self_mul_conjTranspose X
  have ho := hermitian_absolute_defect_order J hJ hdef
  constructor
  · exact ho.1.diag_nonneg
  · have hdiag := ho.2.diag_nonneg (i := i)
    have heq := block_involution_diagonal_defect J H X hU i
    simp only [Matrix.sub_apply] at hdiag heq ⊢
    linarith

#print axioms hermitian_absolute_defect_order
#print axioms block_absolute_diagonal_defect_bound

end AiMath.Quantum
