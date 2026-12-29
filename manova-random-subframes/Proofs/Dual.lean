module

public import Proofs.TestTrace
import Mathlib.Tactic.Linarith

/-! The test operator 2t (tI+T)⁻¹ replaces spectral calculus. -/
@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p t : ℝ} {Y R : Mat κ}

theorem dual_exists (hy : Y.PosSemidef) (ht : 0 < t) :
    ∃ R : Mat κ, R.IsHermitian ∧ R*((t:ℂ) • (1:Mat κ) + Y) = ((2*t:ℝ):ℂ) • (1:Mat κ) := by
  let S := (t:ℂ) • (1:Mat κ) + Y
  have hs : PosDef S := (PosDef.one.smul (by exact_mod_cast ht : (0:ℂ) < t)).add_posSemidef hy
  refine ⟨((2*t:ℝ):ℂ) • S⁻¹,?_,?_⟩
  · rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hs.inv.isHermitian.eq]
  change ((2*t:ℝ):ℂ) • S⁻¹ * S = _
  rw [Matrix.smul_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hs.isUnit)]

theorem dual_trace (hy : Y.PosSemidef) (ht : 0 < t) (h : rt Y = t*Fintype.card κ)
    (hr : R.IsHermitian) (he : R*((t:ℂ) • (1:Mat κ)+Y) = ((2*t:ℝ):ℂ) • (1:Mat κ)) :
    Fintype.card κ ≤ rt R := by
  let S := (t:ℂ) • (1:Mat κ) + Y
  have hs : PosSemidef S := (PosSemidef.one.smul (by exact_mod_cast ht.le : (0:ℂ) ≤ t)).add hy
  have hu : 0 ≤ rt (((1:Mat κ)-R)ᴴ * S * (1-R)) :=
    (Complex.nonneg_iff.mp (hs.conjTranspose_mul_mul_same _).trace_nonneg).1
  change R*S = _ at he
  have hr' : S*R = ((2*t:ℝ):ℂ) • (1:Mat κ) := by
    have hh := congrArg Matrix.conjTranspose he
    simpa [hs.isHermitian.eq,hr.eq] using hh
  rw [conjTranspose_sub,conjTranspose_one,hr.eq,sub_mul,one_mul,he,sub_mul,mul_sub,mul_one,hr',
    Matrix.smul_mul,one_mul,smul_sub,rt_sub,rt_sub,rt_sub,rt_smul,rt_smul,rt_one] at hu
  rw [show rt S = t*Fintype.card κ+t*Fintype.card κ by unfold S; rw [rt_add,h,rt_smul,rt_one]] at hu
  apply le_of_mul_le_mul_left _ ht
  linarith

omit [DecidableEq ι] in
theorem dual_energy (B : Matrix κ ι ℂ) (hr : R.IsHermitian)
    (he : R*((t:ℂ) • (1:Mat κ)+Y) = ((2*t:ℝ):ℂ) • (1:Mat κ)) (ht : 0 < t) :
    rt ((R*B)ᴴ * Y * (R*B)) ≤ t * rt (Bᴴ * B) := by
  let L := R*B
  have hL : Lᴴ * B = Bᴴ*L := by
    unfold L;rw [conjTranspose_mul,hr.eq,Matrix.mul_assoc]
  have hi : Lᴴ*Y = ((2*t:ℝ):ℂ) • Bᴴ - (t:ℂ) • Lᴴ := by
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one] at he
    rw [show Lᴴ = Bᴴ * R by rw [show L = R*B from rfl,conjTranspose_mul,hr.eq],
      Matrix.mul_assoc,eq_sub_of_add_eq' he,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one]
  have hu := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (B-L)).trace_nonneg).1
  change 0 ≤ rt ((B-L)ᴴ*(B-L)) at hu
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hL,rt_sub,rt_sub,rt_sub] at hu
  change rt (Lᴴ*Y*L) ≤ _
  rw [hi,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,rt_sub,rt_smul,rt_smul]
  linarith [mul_nonneg ht.le hu]

theorem dual_choice (B : Matrix κ ι ℂ) (hp : 0 < p) (hq : p ≤ 1) (ht : 0 < t)
    (h : rt (T p B) = t*Fintype.card κ) :
    ∃ L : Matrix κ ι ℂ, cross p B B ≤ cross p B L ∧ rt (Lᴴ*T p B*L) ≤ t * rt (Bᴴ*B) := by
  have hy := T_psd ⟨hp.le,hq⟩ B
  obtain ⟨R,hr,he⟩ := dual_exists hy ht
  refine ⟨R*B,?_,dual_energy B hr he ht⟩
  apply le_of_mul_le_mul_left _ hp
  rw [cross_trace _ _ hr,self_trace,h]
  have hd := dual_trace hy ht h hr he
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one] at he
  rw [eq_sub_of_add_eq' he,rt_sub,rt_smul,rt_smul,rt_one]
  linarith [mul_le_mul_of_nonneg_left hd ht.le]

end ManovaMoments
