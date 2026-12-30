module

public import Proofs.BinaryExtend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}


def repeatBlock (Z : Matrix (Fin m) (ι ⊕ κ) ℂ) := join Z (Z.submatrix id Sum.inl)

omit [DecidableEq ι] [DecidableEq κ] in
theorem repeat_bound (Z : Matrix (Fin m) (ι ⊕ κ) ℂ) (h : Z*Zᴴ=1) :
    PosSemidef (1+1-repeatBlock Z * (repeatBlock Z)ᴴ) := by
  let A := Z.submatrix id Sum.inl
  let B := Z.submatrix id Sum.inr
  have he : join A B = Z := by
    ext i j;cases j <;> rfl
  have hh := join_product A B
  rw [he,h] at hh
  rw [repeatBlock,join_product,h,add_sub_add_left_eq_sub]
  change PosSemidef (1-A*Aᴴ)
  rw [hh,add_sub_cancel_left]
  exact posSemidef_self_mul_conjTranspose _

def lifted (Z : Matrix (Fin m) (ι ⊕ κ) ℂ) :=
  (Real.sqrt ((Fintype.card (ι ⊕ κ):ℝ)/m):ℂ) • repeatBlock Z

omit [DecidableEq ι] [DecidableEq κ] in
theorem lift_bound (Z : Matrix (Fin m) (ι ⊕ κ) ℂ) (h : Z*Zᴴ=1) :
    PosSemidef (((2:ℂ)*Fintype.card (ι ⊕ κ)/m) • 1 - lifted Z * (lifted Z)ᴴ) := by
  let v := (Fintype.card (ι ⊕ κ):ℝ)/m
  have hv : 0 ≤ v := by unfold v; positivity
  have he := (repeat_bound Z h).smul (by exact_mod_cast hv : (0:ℂ) ≤ (v:ℂ))
  have hs : (Real.sqrt v:ℂ)^2=(v:ℂ) := by exact_mod_cast Real.sq_sqrt hv
  rw [smul_sub,←two_smul ℂ,smul_smul] at he
  rw [lifted,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,←pow_two,hs]
  rwa [show (2:ℂ)*Fintype.card (ι ⊕ κ)/m = v*2 by unfold v;push_cast;ring]

omit [DecidableEq ι] [DecidableEq κ] in
theorem lifted_sign (Z : Matrix (Fin m) (ι ⊕ κ) ℂ) (h : BinaryEntries (Fintype.card (ι ⊕ κ)) Z)
    (hN : 0 < Fintype.card (ι ⊕ κ)) : BinaryEntries m (lifted Z) := by
  let N := Fintype.card (ι ⊕ κ)
  have he : BinaryEntries N (repeatBlock Z) := by
    intro i j
    cases j with
    | inl a => exact h i a
    | inr b => exact h i (.inl b)
  have hn : (Real.sqrt N:ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hN : (0:ℝ) < N)).ne'
  have ht : (Real.sqrt ((N:ℝ)/m):ℂ) * (Real.sqrt N:ℂ)⁻¹ = (Real.sqrt m:ℂ)⁻¹ := by
    rw [Real.sqrt_div (by positivity),Complex.ofReal_div,div_eq_mul_inv,mul_right_comm,
      mul_inv_cancel₀ hn,one_mul]
  intro i j
  rw [lifted,Matrix.smul_apply,smul_eq_mul]
  rcases he i j with hh|hh
  · exact Or.inl (by rw [hh,ht])
  exact Or.inr (by rw [hh,mul_neg,ht])

def padded (Z : Matrix (Fin m) (ι ⊕ κ) ℂ) := join Z (0:Matrix (Fin m) ι ℂ)

omit [DecidableEq ι] [DecidableEq κ] in
theorem lift_factor (Z : Matrix (Fin m) (ι ⊕ κ) ℂ) (h : BinaryEntries (Fintype.card (ι ⊕ κ)) Z)
    (hN : 0 < Fintype.card (ι ⊕ κ)) (hm : 0<m) (i j) :
    padded Z i j = lifted Z i j * Real.sqrt (squared (fun k => padded Z k j)) := by
  let N := Fintype.card (ι ⊕ κ)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  cases j with
  | inr b => simp [padded,join,squared]
  | inl a =>
    have he : squared (fun k => Z k a) = (m:ℝ)/N := by
      simp [squared,h.norm,N,div_eq_mul_inv]
    have ht : (Real.sqrt ((N:ℝ)/m):ℂ) * Real.sqrt ((m:ℝ)/N) = 1 := by
      rw [←Complex.ofReal_mul,←Real.sqrt_mul (by positivity),show (N:ℝ)/m*(m/N)=1 by
        field_simp,Real.sqrt_one,Complex.ofReal_one]
    change Z i a = (Real.sqrt ((N:ℝ)/m):ℂ) * Z i a * Real.sqrt (squared (fun k => Z k a))
    rw [he,mul_right_comm,ht,one_mul]


end Binary

end ManovaMoments
