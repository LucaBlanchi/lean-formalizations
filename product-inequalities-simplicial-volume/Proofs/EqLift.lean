module

public import Proofs.Realize

@[expose] public section
open Finset Equiv
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {K : Family} {p n : ℕ}

def promoted (σ : Perm (Fin (p+1))) : Perm (Fin (p+2)) := Perm.decomposeFin'Symm 0 σ

@[simp] theorem promoted_zero (σ : Perm (Fin (p+1))) : promoted σ 0 = 0 := by simp [promoted]

@[simp] theorem promoted_succ (σ : Perm (Fin (p+1))) (i : Fin (p+1)) :
    promoted σ i.succ = (σ i).succ := by simp [promoted]

@[simp] theorem promoted_sign (σ : Perm (Fin (p+1))) : sgn (promoted σ) = sgn σ := by
  simp [promoted,sgn,Perm.sign_decomposeFin'Symm]

@[simp] theorem promoted_mul (σ τ : Perm (Fin (p+1))) :
    promoted (σ * τ) = promoted σ * promoted τ := by
  apply Equiv.ext
  intro i
  cases i using Fin.cases <;> simp

@[simp] theorem promoted_swap (i j : Fin (p+1)) :
    promoted (swap i j) = swap i.succ j.succ := by
  apply Equiv.ext
  intro k
  cases k using Fin.cases with
  | zero => rw [promoted_zero,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
  | succ k =>
    rw [promoted_succ]
    by_cases h : k = i
    · simp [h]
    by_cases e : k = j
    · simp [e]
    rw [swap_apply_of_ne_of_ne h e,swap_apply_of_ne_of_ne (by simpa using h) (by simpa using e)]

theorem promote_skew (σ : Perm (Fin (p+1))) :
    (⇑(promoted (promoted σ)) ∘ swap 0 1) = ((swap 0 1) ∘ ⇑(promoted (promoted σ))) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [Function.comp_apply,swap_apply_left,promoted_zero]
    exact promoted_succ (promoted σ) 0 |>.trans (by rw [promoted_zero];rfl)
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      change promoted (promoted σ) (swap 0 1 1) = swap 0 1 (promoted (promoted σ) (Fin.succ 0))
      rw [swap_apply_right,promoted_succ,promoted_zero,promoted_zero]
      exact (swap_apply_right (0 : Fin (p+3)) 1).symm
    | succ k =>
      have e (i : Fin (p+1)) : swap 0 1 i.succ.succ = i.succ.succ :=
        swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
          change i.succ.succ ≠ (0 : Fin (p+2)).succ
          exact fun H => Fin.succ_ne_zero _ (Fin.succ_injective _ H))
      simp only [Function.comp_apply,e,promoted_succ]

theorem rest_alt_signed (x : C K n) (σ : Perm (Fin n)) :
    sgn σ • rest K σ (alt K n x) = alt K n x := by
  have E : sgn σ • (rest K σ).comp (alt K n) = alt K n := by
    refine lin_ext ?_
    intro u
    rw [LinearMap.smul_apply,LinearMap.comp_apply,alt_basis,map_smul,map_sum,smul_comm,Finset.smul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ ?_
    intro τ
    change _ = sgn (τ * σ) • basis (K.res u (τ * σ))
    rw [map_smul,rest_basis,K.compose,smul_smul,sgn_mul,mul_comm]
    rfl
  exact DFunLike.congr_fun E x

def balancedLift (z : C K (p+3)) : C K (p+3) :=
  (mass (p+1))⁻¹ • ∑ σ : Perm (Fin (p+1)), sgn σ • rest K (promoted (promoted σ)) z

theorem balanced_bound (z : C K (p+3)) : ‖balancedLift z‖ ≤ ‖z‖ := by
  rw [balancedLift,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mass_pos _)),
    inv_mul_le_iff₀ (mass_pos _)]
  refine (norm_sum_le _ _).trans ?_
  have E : mass (p+1) * ‖z‖ = ∑ _ : Perm (Fin (p+1)), ‖z‖ := by simp [mass]
  rw [E]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs,sgn_abs,one_mul]
  exact norm_rest_le _ _

theorem balanced_marginal (z : C K (p+3)) (x : C K (p+2))
    (h : rest K (0 : Fin (p+3)).succAbove z = alt K (p+2) x) :
    rest K (0 : Fin (p+3)).succAbove (balancedLift z) = alt K (p+2) x := by
  rw [Fin.succAbove_zero] at h ⊢
  rw [balancedLift,map_smul,map_sum]
  have E (σ : Perm (Fin (p+1))) :
      rest K Fin.succ (sgn σ • rest K (promoted (promoted σ)) z) = alt K (p+2) x := by
    have e : (⇑(promoted (promoted σ)) ∘ Fin.succ) = Fin.succ ∘ promoted σ :=
      funext (promoted_succ _)
    rw [map_smul,rest_comp,e,←rest_comp,h,←promoted_sign σ,rest_alt_signed]
  simp_rw [E]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (mass_pos _).ne' _

theorem balanced_skew (z : C K (p+3)) (h : rest K (swap 0 1) z = -z) :
    rest K (swap 0 1) (balancedLift z) = -balancedLift z := by
  rw [balancedLift,map_smul,map_sum,←smul_neg,←sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [map_smul,rest_comp,promote_skew,←rest_comp,h,map_neg,smul_neg]

theorem balanced_perm (z : C K (p+3)) (i j : Fin (p+1)) (h : i ≠ j) :
    rest K (swap i.succ.succ j.succ.succ) (balancedLift z) = -balancedLift z := by
  rw [balancedLift,map_smul,map_sum,←smul_neg,←sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (swap i j)) _ _ ?_
  intro σ
  have e : sgn (swap i j) = -1 := by simp [sgn,Perm.sign_swap h]
  change _ = -(sgn (σ * swap i j) • rest K (promoted (promoted (σ * swap i j))) z)
  rw [map_smul,rest_comp,sgn_mul,e,mul_neg_one,neg_smul,neg_neg,promoted_mul,promoted_mul,
    promoted_swap,promoted_swap]
  rfl

end
end ProductVolume.Singular
