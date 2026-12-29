module

public import Proofs.Family
public import Proofs.DualCost

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Diagonal Finset
open scoped Classical commutatorElement
noncomputable section

variable {E J : Type} [Group E] [Group J] {n : ℕ}

def averaged (x : Fin (n+1) → E) : Bar.C E n :=
  (Fintype.card (P (n+1)) : ℝ)⁻¹ • ∑ σ : P (n+1), parity σ • Bar.gen (x ∘ σ)

def mark (x y : E) : Bar.C E 2 := averaged ![1,x,x*y] - averaged ![1,y,y*x]

theorem averaged_eq (x : Fin (n+1) → E) :
    averaged x = (signedAction E).alt n (Bar.gen x) := by
  simp only [signed_action,signed,map_smul,map_sum,Bar.proj_basis,averaged]

theorem fixed_average (x : Fin (n+1) → E) :
    (signedAction E).alt n (averaged x) = averaged x := by
  have hh (σ : P (n+1)) :
      (signedAction E).alt n (parity σ • Bar.gen (x ∘ σ)) = averaged x := by
    rw [map_smul,signed_action,signed_perm,map_smul,smul_smul,parity_sq,one_smul,averaged_eq,signed_action]
  conv_lhs => rw [averaged]
  rw [map_smul,map_sum]
  simp only [hh,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (show (Fintype.card (P (n+1)) : ℝ) ≠ 0 by exact_mod_cast (Fintype.card_pos (α:=P (n+1))).ne'),one_smul]

theorem fixed_mark (x y : E) : (signedAction E).alt 2 (mark x y) = mark x y := by
  rw [mark,map_sub,fixed_average,fixed_average]

theorem norm_mark (x y : E) : ‖mark x y‖ ≤ 2 := by
  rw [mark,averaged_eq,averaged_eq]
  exact (norm_sub_le _ _).trans ((add_le_add (signed_bound _) (signed_bound _)).trans (by norm_num))

theorem map_averaged (u : E →* J) (x : Fin (n+1) → E) :
    Bar.induced u n (averaged x) = averaged (u ∘ x) := by
  simp only [averaged,map_sum,map_smul,Bar.induced_gen,Function.comp_assoc]

theorem map_mark (u : E →* J) (x y : E) :
    Bar.induced u 2 (mark x y) = mark (u x) (u y) := by
  have h (x y : E) : u ∘ ![1,x,x*y] = ![1,u x,u x*u y] := by
    funext j
    fin_cases j <;> simp
  rw [mark,map_sub,map_averaged,map_averaged,h,h,mark]

/-- A fixed pattern of boundaries of unbounded filling norm. -/
def Costly (E : Type) [Group E] := ∀ n : ℕ, ∃ x y : E,
  Commute x y ∧ (∃ w, Bar.bd E 2 w = mark x y) ∧
  ∀ w, Bar.bd E 2 w = mark x y → (n:ℝ) ≤ ‖w‖

/-- Almost minimal filling and an exact, norming cochain. The primitive
is only algebraic and need not be bounded. -/
theorem norming {z : Bar.C E 2} (x : Bar.C E 3) (hx : Bar.bd E 2 x = z)
    (hl : ∀ w, Bar.bd E 2 w = z → (n:ℝ) ≤ ‖w‖) :
    ∃ (w : Bar.C E 3) (f : Bar.Co E 3), Bar.bd E 2 w = z ∧ ‖f‖ ≤ 1 ∧
      f ∈ Exact (Bar.bd E 2) ∧ ‖w‖ ≤ f w + 1 ∧ (n:ℝ) ≤ f w + 1 := by
  let L := (Bar.bd E 2).toLinearMap
  let V := L.ker
  obtain ⟨g,hg,h⟩ := exists_dual_vector'' ℝ (V.mkQL x)
  obtain ⟨w,hw,hw'⟩ := QuotientAddGroup.exists_norm_mk_lt
    (S:=V.toAddSubgroup) (V.mkQL x) (show (0:ℝ)<1 by norm_num)
  change V.mkQL w = V.mkQL x at hw
  have hh : Bar.bd E 2 w = z := by
    rw [← hx,← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.eq V).mp hw
  refine ⟨w,g.comp V.mkQL,hh,?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    exact (g.le_opNorm _).trans (mul_le_mul hg
      (Submodule.Quotient.norm_mk_le _ _) (norm_nonneg _) zero_le_one)
  · obtain ⟨B,hB⟩ := (g.toLinearMap.comp L.quotKerEquivRange.symm.toLinearMap).exists_extend
    refine ⟨B,fun t => ?_⟩
    have H := DFunLike.congr_fun hB (L.quotKerEquivRange (Submodule.Quotient.mk t))
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,
      LinearMap.quotKerEquivRange_apply_mk,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at H
    exact H
  · rw [ContinuousLinearMap.comp_apply,hw,h]
    exact hw'.le
  · rw [ContinuousLinearMap.comp_apply,hw,h]
    exact (hl w hh).trans hw'.le

end
end ZeroSeminorm.Obstruction
