module

public import Proofs.RealRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ ρ : ℝ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem diag_gram (Z : Matrix κ ι ℂ) (i : ι) :
    (Zᴴ*Z) i i = ((squared (fun j => Z j i)):ℂ) := by
  simp only [squared,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.ofReal_sum]
  exact sum_congr rfl fun j _ => by rw [mul_comm,Complex.mul_conj,Complex.sq_norm]

omit [DecidableEq ι] [DecidableEq κ] in
theorem sqm_cols (Z : Matrix κ ι ℂ) :
    sqm Z = ∑ i, squared (fun j => Z j i) := by
  simp only [sqm,rt,trace,Matrix.diag_apply,diag_gram,Complex.re_sum,Complex.ofReal_re]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem one_column (hg : 0 < γ) (hr : 0 < ρ) (z f : κ → ℂ) (hf : squared f=1)
    (hz : ∀ i, z i = f i * Real.sqrt (squared z)) :
    squared (fun j => (Real.sqrt ρ:ℂ)*f j - (Real.sqrt (ρ/γ):ℂ)*z j) ≤
      ρ/γ^2 * (squared z-γ)^2 := by
  have he : Real.sqrt (ρ/γ)*Real.sqrt γ=Real.sqrt ρ := by
    rw [←Real.sqrt_mul (by positivity),div_mul_cancel₀ _ hg.ne']
  let c := Real.sqrt (ρ/γ)*(Real.sqrt γ-Real.sqrt (squared z))
  have hh (j : κ) : (Real.sqrt ρ:ℂ)*f j - (Real.sqrt (ρ/γ):ℂ)*z j = (c:ℂ)*f j := by
    rw [hz,←he]
    simp only [c,Complex.ofReal_mul,Complex.ofReal_sub];ring
  have ht : squared (fun j => (Real.sqrt ρ:ℂ)*f j - (Real.sqrt (ρ/γ):ℂ)*z j) = c^2 := by
    simp only [squared,hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,←Finset.mul_sum]
    change c^2 * squared f = _
    rw [hf,mul_one]
  rw [ht]
  have hv : 0 ≤ squared z := sum_nonneg fun _ _ => sq_nonneg _
  have hx : γ ≤ (Real.sqrt γ+Real.sqrt (squared z))^2 := by
    nlinarith [Real.sqrt_nonneg (squared z),Real.sqrt_nonneg γ,Real.sq_sqrt hg.le]
  have hx' : γ*(Real.sqrt γ-Real.sqrt (squared z))^2 ≤ (squared z-γ)^2 := by
    refine (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_eq ?_
    rw [←mul_pow,←sq_sub_sq,Real.sq_sqrt hg.le,Real.sq_sqrt hv,sub_sq_comm]
  unfold c
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact le_trans (le_of_eq (show _ = ρ/γ^2*(γ*(Real.sqrt γ-Real.sqrt (squared z))^2) by field_simp))
    (mul_le_mul_of_nonneg_left hx' (by positivity))

theorem normalization [Nonempty κ] (Z : Matrix κ ι ℂ) (h : Z*Zᴴ=1) (hrz : ∀ i j, (Z i j).im=0) :
    ∃ F : Matrix κ ι ℂ, PosDef (F*Fᴴ) ∧ (∀ i, (Fᴴ*F) i i = 1) ∧ (∀ i j, (F i j).im=0) ∧
    ∀ γ ρ : ℝ, 0 < γ → 0 < ρ →
      sqm (((Real.sqrt ρ:ℝ):ℂ) • F - ((Real.sqrt (ρ/γ):ℝ):ℂ) • Z) ≤ ρ/γ^2*diagCost (Zᴴ*Z) γ := by
  let z (i : ι) := fun j => Z j i
  choose f hf hreal hcols using fun i => unit_factor (z i) (fun j => hrz j i)
  let F : Matrix κ ι ℂ := of fun j i => f i j
  let D := diagonal (fun i => (Real.sqrt (squared (z i)):ℂ))
  have hd : F*D=Z := by
    ext j i
    rw [mul_diagonal]
    exact (hcols i j).symm
  have hh : Injective Fᴴ.mulVec := by
    intro x y he
    have hu := congrArg (fun u => Z *ᵥ Dᴴ *ᵥ u) he
    simp only [mulVec_mulVec,←conjTranspose_mul,hd,h,one_mulVec] at hu
    exact hu
  refine ⟨F,?_,?_,fun i j => hreal j i,?_⟩
  · have hu := PosDef.one.conjTranspose_mul_mul_same hh
    rwa [conjTranspose_conjTranspose,Matrix.mul_one] at hu
  · intro i
    rw [diag_gram,←Complex.ofReal_one];exact congrArg Complex.ofReal (hf i)
  intro γ ρ hg hr
  rw [sqm_cols,diagCost,Finset.mul_sum]
  apply sum_le_sum;intro i _
  rw [diag_gram,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact one_column hg hr (z i) (f i) (hf i) (hcols i)

end ManovaMoments
