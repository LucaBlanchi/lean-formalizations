module

public import Proofs.Fock

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv Singular
noncomputable section
variable {V : Type*} {n : ℕ}

def total (F : Form V n) (x : Fin n → V) :=
  ∑ σ : Perm (Fin n), sgn σ * F (x ∘ σ)

theorem alternating_total (F : Form V n) : alternating (total F) := by
  intro x τ
  rw [total,total,mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  change _ = sgn τ * (sgn (τ*σ) * F _)
  have e : sgn τ * sgn τ = 1 := by rw [← sq,← sq_abs,sgn_abs,one_pow]
  rw [sgn_mul,← mul_assoc,← mul_assoc,e,one_mul]
  rfl

theorem total_head (F : Form V (n+1)) (x : Fin (n+2) → V) (v : V → ℝ) :
    total (fun y : Fin (n+2) → V => v (y 0) * F (y ∘ Fin.succ)) x =
      E v (total F) x := by
  rw [total,E_apply]
  simp only [total,mul_sum]
  rw [← Fintype.sum_prod_type' (fun i σ => (-1:ℝ)^i.val * v (x i) *
    (sgn σ * F ((x ∘ i.succAbove) ∘ σ)))]
  symm
  refine Fintype.sum_equiv Perm.decomposeFin'.symm _ _ ?_
  rintro ⟨i,σ⟩
  let τ := Perm.decomposeFin'Symm i σ
  have hp : (x ∘ τ) ∘ Fin.succ = (x ∘ i.succAbove) ∘ σ := by ext; simp [τ]
  have hs : sgn τ = (-1:ℝ)^i.val * sgn σ := by simp [sgn,τ,Perm.sign_decomposeFin'Symm]
  change _ = sgn τ * (v ((x ∘ τ) 0) * F ((x ∘ τ) ∘ Fin.succ))
  rw [hp,hs,show (x ∘ τ) 0 = x i by simp [τ]]
  ring

theorem total_eq {F : Form V n} (h : alternating F) : total F = mass n • F := by
  ext x
  have H (σ : Perm (Fin n)) : sgn σ * F (x ∘ σ) = F x := by
    rw [h x σ,← mul_assoc,← sq,← sq_abs,sgn_abs,one_pow,one_mul]
  simp only [total,H,sum_const,card_univ,nsmul_eq_mul,Pi.smul_apply,smul_eq_mul,mass]

theorem alternating.create {F : Form V n} (h : alternating F) (v : V → ℝ) :
    alternating (E v F) := by
  cases n with
  | zero =>
    intro x σ
    rw [show σ = 1 by ext;omega];simp [sgn]
  | succ k =>
    have H := alternating_total (fun y : Fin (k+2) → V => v (y 0) * F (y ∘ Fin.succ))
    intro x σ
    have H' := H x σ
    rw [total_head,total_head,total_eq h,map_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_left_comm (sgn σ)] at H'
    exact mul_left_cancel₀ (mass_pos _).ne' H'

end
end ProductVolume.Fock
