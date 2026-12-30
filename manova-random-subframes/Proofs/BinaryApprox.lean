module

public import Proofs.BinaryDuplicate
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


structure Approx (F Z : Matrix (Fin m) ι ℂ) (γ D : ℝ) : Prop where
  sign : BinaryEntries m F
  ortho : Z*Zᴴ=1
  cost : diagCost (Zᴴ*Z) γ + offFourth (Zᴴ*Z) ≤ D
  factor : ∀ i j, Z i j = F i j * Real.sqrt (squared (fun k => Z k j))

variable {γ D : ℝ} {F Z : Matrix (Fin m) ι ℂ}

theorem Approx.pos (h : Approx F Z γ D) : PosDef (F*Fᴴ) := by
  let W := diagonal (fun i => (Real.sqrt (squared (fun k => Z k i)):ℂ))
  have hd : F*W=Z := by
    ext j i
    rw [mul_diagonal]
    exact (h.factor j i).symm
  have hh : Injective Fᴴ.mulVec := by
    intro x y he
    have hu := congrArg (fun u => Z *ᵥ Wᴴ *ᵥ u) he
    simp only [mulVec_mulVec,←conjTranspose_mul,hd,h.ortho,one_mulVec] at hu
    exact hu
  have hu := PosDef.one.conjTranspose_mul_mul_same hh
  rwa [conjTranspose_conjTranspose,Matrix.mul_one] at hu

theorem Approx.unit (h : Approx F Z γ D) (hm : 0 < m) (j) : (Fᴴ*F) j j = 1 := by
  rw [h.sign.diag,Fintype.card_fin,div_self (by positivity),Complex.ofReal_one]

theorem Approx.close (h : Approx F Z γ D) (hm : 0 < m) (hg : 0 < γ) {ρ : ℝ} (hr : 0 < ρ) :
    sqm ((Real.sqrt ρ:ℂ) • F - (Real.sqrt (ρ/γ):ℂ) • Z) ≤ ρ/γ^2*D := by
  have he (i) : squared (fun j => F j i) = 1 := by
    rw [←Complex.ofReal_inj,←diag_gram,h.unit hm,Complex.ofReal_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (offFourth_pos _)).trans h.cost) (by positivity : 0 ≤ ρ/γ^2))
  rw [sqm_cols,diagCost,Finset.mul_sum]
  apply sum_le_sum;intro i _
  rw [diag_gram,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact one_column hg hr (fun j => Z j i) (fun j => F j i) (he i) (fun j => h.factor j i)

theorem approx_block (Z : Matrix (Fin m) (Fin d ⊕ Fin r) ℂ)
    (hz : Z*Zᴴ=1) (hs : BinaryEntries (d+r) Z)
    (hb : offFourth (Zᴴ*Z) ≤ 1525) (hm : 0<m) (hN : m ≤ d+r) (hn : d+r+d=n)
    (e : Fin n ≃ (Fin d ⊕ Fin r) ⊕ Fin d) :
    let F := (lifted Z).submatrix id e
    let A := (padded Z).submatrix id e
    Approx F A ((m:ℝ)/n) (1525+d) ∧ PosSemidef (((2:ℂ)*(d+r)/m) • 1 - F*Fᴴ) := by
  have hc : Fintype.card (Fin d ⊕ Fin r) = d+r := by simp
  have hp : 0 < Fintype.card (Fin d ⊕ Fin r) := hc.symm ▸ hm.trans_le hN
  have hu : BinaryEntries (Fintype.card (Fin d ⊕ Fin r)) Z := by rwa [hc]
  dsimp only
  refine ⟨⟨fun i j => lifted_sign Z hu hp i (e j),?_,?_,
    fun i j => lift_factor Z hu hp hm i (e j)⟩,?_⟩
  · rw [move_ortho,padded,join_product,hz];simp
  · rw [move_fit,padded,pad_fit _ _ _ hu,hc]
    have hn' : (d+r:ℝ)+d=n := by exact_mod_cast hn
    have hm' : (m:ℝ) ≤ d+r := by exact_mod_cast hN
    have hh := pad_cost (Nat.cast_nonneg m) (by exact_mod_cast hm.trans_le hN : (0:ℝ)<d+r)
      hm' (show (d+r:ℝ)≤n by linarith)
    rw [show (n:ℝ)-(d+r)=d by linarith] at hh
    push_cast;linarith
  rw [move_ortho]
  have ht := lift_bound Z hz
  rw [hc,Nat.cast_add] at ht
  exact ht


end Binary

end ManovaMoments
