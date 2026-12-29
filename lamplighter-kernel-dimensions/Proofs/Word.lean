module

public import Proofs.Quotient
public import Proofs.Model

@[expose] public noncomputable section

namespace LampKernel

open Classical Finsupp

/-- 4(P₀t − t⁻¹P₀ − Q₋₁B + Q₀a₂), expanded in ℤF₃. -/
def universalWord : Word :=
  single fT 2 + single (fL 0 * fT) 2 +
  single (fT⁻¹) (-2) + single (fT⁻¹ * fL 0) (-2) +
  single (fA 0) (-1) + single (fC * fA 0) 1 +
  single (fL (-1) * fA 0) 1 + single (fL (-1) * (fC * fA 0)) (-1) +
  single (fA 2) 2 + single (fL 0 * fA 2) (-2)

variable {G : Type} [Group G] (φ : F →* G) (v : Space G)

def convolution (T : Word) : Space G := T.sum fun g z => (z : ℂ) • reg (φ g) v

theorem conv_kernel (T : Word) : InKernel T φ v ↔ convolution φ v T = 0 := by
  rw [InKernel, convolution, lp.ext_iff, funext_iff]
  simp only [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, reg_apply]
  rfl

theorem conv_add (T U : Word) :
    convolution φ v (T+U) = convolution φ v T + convolution φ v U := by
  unfold convolution
  exact sum_add_index' (by simp) (by intros; simp [add_smul])

theorem conv_single (g : F) (z : ℤ) :
    convolution φ v (single g z) = (z : ℂ) • reg (φ g) v := by
  unfold convolution
  exact sum_single_index (by simp)

namespace Deck

variable (b : ℕ → Bool) (x : Space (Deck b))

theorem conv_word : convolution (quotient b) x universalWord = (4 : ℂ) • (model b).op x := by
  simp only [universalWord, conv_add, conv_single, map_mul, map_inv, eval_t,
    eval_l, eval_a, eval_c, move_inv, reg_mul, System.op, System.P, System.Q,
    System.B, System.T, System.A, System.C, System.L, model, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply,
    map_add, map_sub, map_smul, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
  module

theorem word_kernel : InKernel universalWord (quotient b) x ↔ (model b).op x = 0 := by
  rw [conv_kernel, conv_word, smul_eq_zero]
  norm_num

end Deck
end LampKernel
