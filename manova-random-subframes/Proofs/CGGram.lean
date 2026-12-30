module

public import Proofs.CGPair
public import Proofs.SamplingRIP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace CG
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {A : Mat ι} {K ρ η : ℝ} {x y u v p r b : ι → ℂ}

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem op_bound (F : Matrix κ ι ℂ) (hk : 0 < K) (h : PosSemidef ((K:ℂ) • 1 - F*Fᴴ))
    (x : ι → ℂ) :
    pair (F *ᵥ x) (F *ᵥ x) ≤ K * pair x x := by
  let y := F *ᵥ x
  have hh : 0 ≤ pair y (((K:ℂ) • 1 - F*Fᴴ) *ᵥ y) := (h.dotProduct_mulVec_nonneg y).1
  rw [sub_mulVec,smul_mulVec,one_mulVec,←mulVec_mulVec,pair_sub,pair_scale,adj F y (Fᴴ *ᵥ y)] at hh
  have ht := pair_pos (Fᴴ *ᵥ y - (K:ℂ) • x)
  rw [pair_sub,pair_sub',pair_sub',pair_scale',pair_scale, pair_scale,pair_scale',
    swap x (Fᴴ *ᵥ y),←adj F y x] at ht
  apply le_of_mul_le_mul_left _ hk
  unfold y at *
  linarith

omit [DecidableEq κ] in
theorem mask_pair (d : Bits ι) (x : ι → ℂ) :
    pair (mask 0 d *ᵥ x) (mask 0 d *ᵥ x) ≤ pair x x := by
  rw [pair_sq,pair_sq,squared,squared]
  refine sum_le_sum fun i _ => ?_
  rw [mask,mulVec_diagonal]
  cases d i <;> simp [bit]

theorem gram_bounds (F : Matrix κ ι ℂ) (hk : 0 < K) (h : PosSemidef ((K:ℂ) • 1 - F*Fᴴ))
    (d : Bits ι) (hr : 0 ≤ ρ) (x : ι → ℂ) :
    cost (1+(ρ:ℂ) • ConvexLaw.subgram F d) x ∈ Set.Icc (pair x x) ((1+ρ*K)*pair x x) := by
  rw [cost,add_mulVec,one_mulVec,smul_mulVec,pair_add,pair_scale,ConvexLaw.subgram,
    ←mulVec_mulVec,adj,conjTranspose_conjTranspose,←mulVec_mulVec,add_mul,one_mul,mul_assoc]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hr (pair_pos _)),?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((op_bound F hk h _).trans (mul_le_mul_of_nonneg_left (mask_pair d x) hk.le)) hr)


end CG

end ManovaMoments
