module

public import Proofs.FrameBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped ComplexConjugate

def dft (n : ℕ) (w : ℂ) : Mat (Fin n) :=
  of fun i j => w^(i.val * j.val) / Real.sqrt n

variable {n : ℕ} {w : ℂ}
theorem dft_unit (hn : 0 < n) (hw : IsPrimitiveRoot w n) :
    dft n w * (dft n w)ᴴ = 1 := by
  ext i j
  have hh : ((Real.sqrt n : ℝ):ℂ)^2 = n := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have he (k : Fin n) : dft n w i k * (dft n w)ᴴ k j =
      (w^i.val / w^j.val)^k.val / n := by
    rw [conjTranspose_apply,Complex.star_def]
    simp only [dft,of_apply]
    rw [map_div₀,map_pow,Complex.conj_ofReal,←Complex.inv_eq_conj (hw.norm'_eq_one hn.ne'),
      inv_pow,div_mul_div_comm,←sq,hh,div_pow,pow_mul,pow_mul];simp only [div_eq_mul_inv]
  rw [Matrix.mul_apply,one_apply]
  simp only [he,←Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => (w^i.val/w^j.val)^k) n,fft hw i.isLt j.isLt]
  by_cases h : i = j
  · simp [h,div_self (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  simp [h,show i.val ≠ j.val from fun he => h (Fin.ext he)]

theorem dft_norm (hw : IsPrimitiveRoot w n) (i j : Fin n) :
    ‖dft n w i j‖^4 = 1/(n:ℝ)^2 := by
  have hn := (Nat.zero_le _).trans_lt i.isLt
  simp only [dft,of_apply,norm_div,norm_pow,hw.norm'_eq_one hn.ne',one_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow]
  rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def pair (U : Mat κ) : Matrix κ (κ ⊕ κ) ℂ :=
  of fun i x => Sum.elim (fun j => (1:Mat κ) i j) (fun j => U i j) x

theorem pair_left (U : Mat κ) : pair U * (pair U)ᴴ = 1 + U * Uᴴ := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  change ((1:Mat κ) * (1:Mat κ)ᴴ) i j + (U * Uᴴ) i j = _
  simp

theorem pair_right (U : Mat κ) (hu : U * Uᴴ = 1) :
    (pair U)ᴴ * pair U = fromBlocks 1 U Uᴴ 1 := by
  have h' : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  ext x y
  cases x <;> cases y
  · change ((1:Mat κ)ᴴ * (1:Mat κ)) _ _ = _
    simp
  · change ((1:Mat κ)ᴴ * U) _ _ = _
    simp
  · change (Uᴴ * (1:Mat κ)) _ _ = _
    simp
  · change (Uᴴ * U) _ _ = _
    simp [h']

theorem pair_tight (U : Mat κ) (hu : U * Uᴴ = 1) : Tight (1/2) (pair U) := by
  constructor
  · rw [pair_left,hu,smul_add,←add_smul,show (((1/2:ℝ):ℂ)+((1/2:ℝ):ℂ))=1 by norm_num,one_smul]
  intro i
  cases i <;> simp [pair_right _ hu]

theorem pair_coherence (hn : 0 < n) (hw : IsPrimitiveRoot w n) :
    coherence (pair (dft n w)) = 1/n := by
  have ht (i j : Fin n) : (if i=j then 0 else ‖(1:Mat (Fin n)) i j‖^4) = 0 := by
    by_cases h : i=j <;> simp [h,one_apply]
  simp only [coherence,pair_right _ (dft_unit hn hw),Fintype.sum_sum_type,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Sum.inl.injEq,Sum.inr.injEq,ht,
    Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,dft_norm hw,conjTranspose_apply,norm_star,
    sum_const_zero,zero_add,add_zero,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
    Fintype.card_sum,Nat.cast_add]
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp

end ManovaMoments
