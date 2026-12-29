module

public import Proofs.OptimalReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def leverage (B : Matrix κ ι ℂ) (b : Bits ι) := Bᴴ * W B b * B
def leverage2 (B : Matrix κ ι ℂ) (b : Bits ι) := (W B b * B)ᴴ * (W B b * B)
def hole (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) := 1 - val B (W B b) B i
def strength (B : Matrix κ ι ℂ) (i : ι) := 1 + ((Bᴴ * B) i i).re
def dropGain (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) := (leverage2 B b i i).re / hole B b i

omit [Fintype κ] [DecidableEq κ] in
theorem single_entry (A : Matrix κ ι ℂ) (D : Matrix ι κ ℂ) (k : ι) (i j : κ) :
    (A*Matrix.single k k (1:ℂ)*D) i j = A i k*D k j := by
  rw [Matrix.mul_apply,sum_eq_single k]
  · simp
  · intro j _ hj
    rw [mul_single_apply_of_ne _ _ _ _ _ hj,zero_mul]
  · simp

theorem W_contraction (B : Matrix κ ι ℂ) (b : Bits ι) : PosSemidef (1-W B b) := by
  let X := B*mask 0 b
  have he : 1-W B b = X*(normal X)⁻¹*Xᴴ := by
    have hh := woodbury Xᴴ
    rw [conjTranspose_conjTranspose] at hh
    unfold W ridge
    rw [←ridge_product]
    change 1 - ((1:Mat κ) + X*Xᴴ)⁻¹ = _;rw [hh,sub_sub_cancel];rfl
  rw [he]
  have hx : PosDef (normal X) := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self X)
  exact hx.inv.posSemidef.mul_mul_conjTranspose_same _

theorem leverage_star (B : Matrix κ ι ℂ) (b : Bits ι) : (leverage B b)ᴴ=leverage B b := by
  simp only [leverage,conjTranspose_mul,conjTranspose_conjTranspose,(W_pos _ _).isHermitian.eq,Matrix.mul_assoc]

theorem hole_range (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (hi : b i = true) :
    0 < hole B b i ∧ hole B b i ≤ 1 := by
  have he := val_range B b i
  rw [←hi,update_eq_self] at he
  exact ⟨sub_pos.mpr he.2,sub_le_self _ he.1⟩

theorem hole_inv (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (hi : b i = true) :
    1 = hole B b i * (1+val B (W B (update b i false)) B i) := by
  have he := jump_coord B B B b i
  rw [←hi,update_eq_self,coord_re (W_pos _ _).posSemidef,coord_re (W_pos _ _).posSemidef] at he
  have ha := congrArg Complex.re he
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at ha
  unfold hole
  linarith

theorem hole_weight (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (hi : b i = true) :
    1 ≤ hole B b i * strength B i := by
  have hv := val_pos (W_contraction B (update b i false)) B i
  rw [val,coord,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_apply,Complex.sub_re] at hv
  refine (le_of_eq (hole_inv B b i hi)).trans (mul_le_mul_of_nonneg_left ?_ (hole_range B b i hi).1.le)
  unfold val coord strength
  linarith

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem strength_ge (B : Matrix κ ι ℂ) (i : ι) : 1 ≤ strength B i := by
  rw [strength,diag_gram,Complex.ofReal_re]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end ManovaMoments
