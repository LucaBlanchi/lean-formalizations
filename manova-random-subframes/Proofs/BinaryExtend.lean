module

public import Proofs.BinaryRows
public import Proofs.BinaryOrders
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


def join (A : Matrix (Fin m) ι ℂ) (B : Matrix (Fin m) κ ℂ) : Matrix (Fin m) (ι ⊕ κ) ℂ :=
  of fun i => Sum.elim (A i) (B i)

omit [DecidableEq ι] [DecidableEq κ] in
theorem join_product (A : Matrix (Fin m) ι ℂ) (B : Matrix (Fin m) κ ℂ) :
    join A B * (join A B)ᴴ = A*Aᴴ + B*Bᴴ := by
  ext i j;rw [Matrix.mul_apply,Fintype.sum_sum_type];rfl

theorem pad_fit (Z : Matrix (Fin m) ι ℂ) (d : ℕ) (γ : ℝ)
    (hb : BinaryEntries (Fintype.card ι) Z) :
    let A := join Z (0:Matrix (Fin m) (Fin d) ℂ)
    diagCost (Aᴴ*A) γ + offFourth (Aᴴ*A) =
      Fintype.card ι * ((m:ℝ)/Fintype.card ι-γ)^2 + d*γ^2 + offFourth (Zᴴ*Z) := by
  let A := join Z (0:Matrix (Fin m) (Fin d) ℂ)
  have he (i j : ι) : (Aᴴ*A) (.inl i) (.inl j) = (Zᴴ*Z) i j := rfl
  have hr (i : ι ⊕ Fin d) (j : Fin d) : (Aᴴ*A) i (.inr j) = 0 := by
    simp [A,Matrix.mul_apply,join]
  have hl (i : Fin d) (j : ι ⊕ Fin d) : (Aᴴ*A) (.inr i) j = 0 := by
    simp [A,Matrix.mul_apply,join]
  change diagCost (Aᴴ*A) γ + offFourth (Aᴴ*A) = _
  congr 1
  · rw [diagCost,Fintype.sum_sum_type]
    simp only [he,hb.diag,Fintype.card_fin,hr,zero_sub,norm_neg,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,sum_const,card_univ,nsmul_eq_mul]
  simp [offFourth,Fintype.sum_sum_type,he,hr,hl]

omit [DecidableEq ι] [DecidableEq κ] in
theorem move_ortho (A : Matrix (Fin m) ι ℂ) (e : κ ≃ ι) :
    A.submatrix id e * (A.submatrix id e)ᴴ = A*Aᴴ := by
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]

theorem move_fit (A : Matrix (Fin m) ι ℂ) (e : κ ≃ ι) (γ : ℝ) :
    let B := A.submatrix id e
    diagCost (Bᴴ*B) γ + offFourth (Bᴴ*B) = diagCost (Aᴴ*A) γ + offFourth (Aᴴ*A) := by
  dsimp only
  rw [conjTranspose_submatrix,←submatrix_mul _ _ (⇑e) id _ bijective_id]
  congr 1
  · exact Fintype.sum_equiv e _ _ fun i => rfl
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  simp only [submatrix_apply,Equiv.apply_eq_iff_eq]

theorem pad_cost {N n m : ℝ} (hm : 0 ≤ m) (hN : 0 < N) (hmN : m ≤ N)
    (hn : N ≤ n) :
    N*(m/N-m/n)^2 + (n-N)*(m/n)^2 ≤ n-N := by
  have hh : 0 < n := hN.trans_le hn
  calc
    _ = (n-N)*(m/N)*(m/n) := by field_simp;ring
    _ ≤ (n-N)*1*1 := by gcongr <;> rw [div_le_one (by positivity)] <;> linarith
    _ = _ := by ring


end Binary

end ManovaMoments
