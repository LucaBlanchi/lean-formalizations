module

public import Proofs.Alt

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain
variable {K : Family} {n : ℕ}

theorem slot_sign (σ : Perm (Fin (n+1))) (i : Fin (n+1)) :
    sgn (σ * i.cycleRange) * (-1:ℝ)^i.val = sgn σ := by
  rw [sgn_mul]
  have h : sgn i.cycleRange = (-1:ℝ)^i.val := by simp [sgn,Fin.sign_cycleRange]
  rw [h,mul_assoc,← mul_pow]
  simp

/-- All omitted slots give the same oriented sum. -/
theorem sum_slot (x : K.obj (n+2)) (i : Fin (n+2)) :
    (∑ σ : Perm (Fin (n+2)), sgn σ • ((-1:ℝ)^i.val •
      basis (K.res x (σ ∘ i.succAbove)))) =
    ∑ j : Fin (n+2), (-1:ℝ)^j.val •
      ∑ τ : Perm (Fin (n+1)), sgn τ • basis (K.res x (j.succAbove ∘ τ)) := by
  simp_rw [Finset.smul_sum]
  let e := (Perm.decomposeFin' (n := n)).symm.trans (Equiv.mulRight i.cycleRange)
  symm
  rw [← Fintype.sum_prod_type' (fun (j : Fin (n+2)) (τ : Perm (Fin (n+1))) =>
      (-1:ℝ)^j.val • sgn τ • basis (K.res x (j.succAbove ∘ τ)))]
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨j,τ⟩
  let σ := Perm.decomposeFin'Symm j τ
  have he : e (j,τ) = σ * i.cycleRange := rfl
  have h : (⇑(σ * i.cycleRange) ∘ i.succAbove) = j.succAbove ∘ τ := by
    funext k
    simp [Fin.cycleRange_succAbove,σ]
  have hs : sgn σ = (-1:ℝ)^j.val * sgn τ := by
    simp [sgn,σ, Perm.sign_decomposeFin'Symm]
  rw [he,h,smul_smul,smul_smul,slot_sign,hs]

theorem bd_alt_basis (x : K.obj (n+2)) :
    bd K (n+1) (alt K (n+2) (basis x)) = alt K (n+1) (bd K (n+1) (basis x)) := by
  rw [alt_basis,map_smul,map_sum,bd_basis,map_sum]
  simp only [map_smul,bd_basis, K.compose, alt_basis]
  conv_lhs => arg 2; arg 2; ext σ; rw [Finset.smul_sum]
  rw [sum_comm]
  simp_rw [sum_slot]
  conv_rhs => arg 2; ext i; rw [smul_comm]
  rw [← Finset.smul_sum,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,mass_succ]
  congr 1
  push_cast
  field_simp

theorem bd_alt (x : C K (n+1)) :
    bd K n (alt K (n+1) x) = alt K n (bd K n x) := by
  have h : (bd K n).comp (alt K (n+1)) = (alt K n).comp (bd K n) := by
    apply lin_ext
    intro y
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    cases n with
    | succ n => exact bd_alt_basis y
    | zero =>
      let _ : Unique (Perm (Fin (0+1))) := ⟨⟨1⟩, by intro σ; apply Equiv.ext; intro i; apply Fin.ext; omega⟩
      rw [alt_zero,alt_basis,Fintype.sum_unique, show (default : Perm (Fin (0+1))) = 1 from
        Subsingleton.elim _ _]
      simp [sgn,mass,K.identity]
  exact DFunLike.congr_fun h x

end
end ProductVolume.Singular
