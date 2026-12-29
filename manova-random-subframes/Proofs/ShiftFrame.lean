module

public import Proofs.ShiftEnergy
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

omit [DecidableEq ι] in
theorem shift_projection (F : Matrix κ ι ℂ) (L : Mat κ) (hl : IsUnit L) :
    rowProjection (L*F) = rowProjection F := by
  have h1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Lᴴ).mp
    ((Matrix.isUnit_conjTranspose L).mpr hl))
  have h2 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det L).mp hl)
  have he : (L*F)*(L*F)ᴴ = L*(F*Fᴴ)*Lᴴ := by rw [conjTranspose_mul];simp only [Matrix.mul_assoc]
  rw [rowProjection,he,conjTranspose_mul,Matrix.mul_inv_rev,Matrix.mul_inv_rev,rowProjection]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc Lᴴ (Lᴴ)⁻¹,h1,Matrix.one_mul,←Matrix.mul_assoc L⁻¹,h2,Matrix.one_mul]

open scoped MatrixOrder in
theorem shift_frame [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ) (hf : PosDef (F*Fᴴ))
    (hg : 0 < γ) {a : ℝ≥0} (ha : 0 < a)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι) :
    ∃ (L : Mat κ) (D : ℝ), 1+a/γ ≤ D ∧ Lᴴ*L = (D:ℂ) • powerW F (fun _ => a) ∧
      rowProjection (L*F) = rowProjection F ∧ rt ((L*F)ᴴ * (L*F)) = Fintype.card ι ∧
      PosDef ((L*F)*(L*F)ᴴ) := by
  let W := powerW F (fun _ => a)
  let T := rt (W*(F*Fᴴ))
  let D := (Fintype.card ι:ℝ)/T
  obtain ⟨ht,ht'⟩ := shift_size F hf hg ha hγ he
  have ht0 : 0 < T := ht
  have hd : 0 < D := by unfold D;positivity
  have hW : PosDef W := (PosDef.one.add_posSemidef (power_psd _ _)).inv
  let A := (D:ℂ) • W
  have ha' : PosDef A := hW.smul (by exact_mod_cast hd : (0:ℂ) < D)
  let L := CFC.sqrt A
  have hL : Lᴴ * L = A := by
    have hu : Lᴴ=L := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
    rw [hu];exact CFC.sqrt_mul_sqrt_self _ ha'.posSemidef.nonneg
  have hl : IsUnit L := isUnit_of_mul_isUnit_right (show IsUnit (Lᴴ*L) by rw [hL];exact ha'.isUnit)
  refine ⟨L,D,(le_div_iff₀ ht0).mpr ht',hL,shift_projection F L hl,?_,?_⟩
  · have hh : rt ((L*F)ᴴ * (L*F)) = rt ((Lᴴ*L)*(F*Fᴴ)) := by
      rw [rt,conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,rt]
      simp only [Matrix.mul_assoc]
    rw [hh,hL,show A=(D:ℂ) • W from rfl,Matrix.smul_mul,rt_smul]
    exact div_mul_cancel₀ _ ht0.ne'
  rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc L F]
  exact hf.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hl)

end ManovaMoments
