module

public import Proofs.CGGram
public import Proofs.CGRun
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

theorem solve (F : Matrix κ ι ℂ) (K ρ : ℝ) (hk : 0 < K)
    (h : PosSemidef ((K:ℂ) • 1 - F*Fᴴ)) (hr : 0 ≤ ρ) (d : Bits ι) :
    let A := 1+(ρ:ℂ) • ConvexLaw.subgram F d
    A.PosDef ∧ (∀ x, cost A x ∈ Set.Icc (pair x x) ((1+ρ*K)*pair x x)) ∧
    ∀ b : ι → ℂ, ∀ η : ℝ, 0<η → ∀ j : ℕ, 2*(1+ρ*K)*Real.log (1/η) ≤ j →
      cost A (A⁻¹ *ᵥ b-(run A b j).1) ≤ η^2 * cost A (A⁻¹ *ᵥ b) := by
  let A := 1+(ρ:ℂ) • ConvexLaw.subgram F d
  have ha : A.PosDef := PosDef.one.add_posSemidef
    ((ConvexLaw.subgram_psd F d).smul (by exact_mod_cast hr : (0:ℂ) ≤ ρ))
  have hh := gram_bounds F hk h d hr
  have hw : Bounds A (1+ρ*K) :=
    ⟨ha.isHermitian,le_add_of_nonneg_right (by positivity),fun x => (hh x).1,fun x => (hh x).2⟩
  refine ⟨ha,hh,?_⟩
  intro b η he j hj
  have hu := logarithmic hw (A⁻¹ *ᵥ b) j he hj
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),one_mulVec] at hu
  exact hu


end CG

end ManovaMoments
