module

public import Proofs.Signs
public import Proofs.Alternation

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Chain Finset Equiv.Perm
open scoped Classical
noncomputable section

variable {X : Type} {n : ℕ}

theorem parity_inv (σ : P n) : parity σ⁻¹ = parity σ := by simp [parity]

theorem parity_sq (σ : P n) : parity σ * parity σ = 1 := by
  calc
    _ = parity σ * parity σ⁻¹ := by rw [parity_inv]
    _ = _ := by rw [← parity_mul,mul_inv_cancel]; simp [parity]

theorem norm_parity (σ : P n) : ‖parity σ‖ = 1 := by
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs,Real.sqrt_one] using congrArg Real.sqrt (show parity σ ^ 2 = 1 by rw [sq,parity_sq])

def signed (x : Fin n → X) : Chain (Fin n → X) :=
  (Fintype.card (P n) : ℝ)⁻¹ • ∑ σ : P n, parity σ • basis (x ∘ σ)

theorem signed_perm (x : Fin n → X) (σ : P n) : signed (x ∘ σ) = parity σ • signed x := by
  unfold signed
  rw [smul_comm (parity σ),smul_sum (s:=univ) (r:=parity σ)]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro τ
  change parity τ • basis (_) = parity σ • parity (σ*τ) • basis (x ∘ σ ∘ τ)
  rw [parity_mul,smul_smul,← mul_assoc,parity_sq,one_mul]; rfl

theorem norm_signed (x : Fin n → X) : ‖signed x‖ ≤ 1 := by
  unfold signed
  rw [norm_smul,norm_inv,Real.norm_natCast,inv_mul_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α:=P n))),mul_one]
  exact (norm_sum_le _ _).trans (by simp only [norm_smul,norm_parity,norm_basis];simp)

def rawAlt (X : Type) (n : ℕ) : Raw.R X n →L[ℝ] Raw.R X n :=
  Chain.extend signed 1 norm_signed

@[simp] theorem rawAlt_basis (x : Fin (n+1) → X) :
    rawAlt X n (basis x) = signed x := extend_basis _ _ _ _

def deleteEquiv (i : Fin (n+2)) : Fin (n+2) × P (n+1) ≃ P (n+2) :=
  decomposeFin'.symm.trans (Equiv.mulRight (decomposeFin'Symm i 1)⁻¹)

theorem delete_formula (x : Fin (n+2) → X) (i j : Fin (n+2)) (τ : P (n+1)) :
    parity (deleteEquiv i (j,τ)) • sign i • basis (face (x ∘ deleteEquiv i (j,τ)) i) =
      sign j • parity τ • basis (face x j ∘ τ) := by
  have he : deleteEquiv i (j,τ) * decomposeFin'Symm i 1 = decomposeFin'Symm j τ := by
    change decomposeFin'.symm (j,τ) * (decomposeFin'Symm i 1)⁻¹ * (decomposeFin'Symm i 1) = _
    rw [inv_mul_cancel_right,decomposeFin'_symm]
  have hs := congrArg parity he
  rw [parity_mul,parity_move,parity_move,show parity (1:P (n+1)) = 1 by simp [parity],mul_one] at hs
  have hx : face (x ∘ deleteEquiv i (j,τ)) i = face x j ∘ τ := by
    funext k
    exact congrArg x (DFunLike.congr_fun he k.succ)
  rw [hx,smul_smul,hs,smul_smul]

theorem signed_bd (x : Fin (n+2) → X) :
    Raw.bd X n (signed x) = ∑ i, sign i • signed (face x i) := by
  have he (i : Fin (n+2)) :
      (∑ σ : P (n+2), parity σ • sign i • basis (face (x ∘ σ) i)) =
      ∑ j : Fin (n+2), ∑ τ : P (n+1), sign j • parity τ • basis (face x j ∘ τ) := by
    rw [← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv (deleteEquiv i) _ _ fun p => (delete_formula x i p.1 p.2).symm
  have hc : (Fintype.card (P (n+2)) : ℝ) =
      (n+2:ℝ) * (Fintype.card (P (n+1)) : ℝ) := by
    rw [Fintype.card_congr decomposeFin',Fintype.card_prod,Fintype.card_fin];push_cast;rfl
  unfold signed
  rw [map_smul,map_sum]
  simp only [map_smul,Raw.bd_basis,smul_sum (r:=parity _)]
  change (Fintype.card (P (n+2)) : ℝ)⁻¹ • (∑ σ : P (n+2), ∑ i, parity σ • sign i • basis (face (x ∘ σ) i)) = _
  rw [sum_comm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,hc]
  push_cast
  rw [show (n:ℝ)+1+1=n+2 by ring,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  simp only [smul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun τ _ => smul_comm _ _ _

end
end ZeroSeminorm.Diagonal
