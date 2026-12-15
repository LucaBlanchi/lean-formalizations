module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.GroupTheory.IndexNSmul

@[expose] public section

namespace Matrices.LocalOrder

open Module MvPolynomial
noncomputable section

private theorem dual_rank (W : Type) [AddCommGroup W] [Module.Free ℤ W] [Module.Finite ℤ W] :
    finrank ℤ (Dual ℤ W) = finrank ℤ W := by
  let b := Module.finBasis ℤ W
  rw [finrank_eq_card_basis b.dualBasis,Fintype.card_fin]

theorem separating_index {W ι : Type} [AddCommGroup W] [Module.Free ℤ W]
    [Module.Finite ℤ W] (v : ι → Dual ℤ W) (hv : ∀ x,(∀ i,v i x = 0) → x = 0) :
    (Submodule.span ℤ (Set.range v)).toAddSubgroup.index ≠ 0 := by
  let L := Submodule.span ℤ (Set.range v)
  let f : W →ₗ[ℤ] Dual ℤ L := L.subtype.dualMap.comp (Dual.eval ℤ W)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro x h
    apply hv x
    intro i
    exact DFunLike.congr_fun (show f x = 0 from h) (⟨v i,Submodule.subset_span
      (Set.mem_range_self i)⟩ : L)
  have he : finrank ℤ L = finrank ℤ (Dual ℤ W) := by
    have hu := LinearMap.finrank_le_finrank_of_injective hf
    rw [dual_rank L] at hu
    exact le_antisymm L.finrank_le (by rw [dual_rank W]; exact hu)
  let : Finite ((Dual ℤ W) ⧸ L) := L.finiteQuotientOfFreeOfRankEq he
  exact Nat.card_pos (α := (Dual ℤ W) ⧸ L) |>.ne'

/-- The integral evaluation lattice has bounded index depending only on the
variables and the degree. This avoids denominators from explicit interpolation. -/
theorem evaluation_multiple (ι : Type) [Finite ι] (d : ℕ) :
    ∃ N : ℕ,0 < N ∧ ∀ (P : MvPolynomial ι ℤ),P.totalDegree ≤ d →
      ∀ q : ℤ,(∀ x,q ∣ eval x P) → ∀ α,q ∣ (N:ℤ)*P.coeff α := by
  let W := restrictTotalDegree ι ℤ d
  let v : (ι → ℤ) → Dual ℤ W := fun x =>
    ((eval x).toAddMonoidHom.toIntLinearMap).comp W.subtype
  have hv : ∀ P,(∀ x,v x P = 0) → P = 0 := by
    intro P h
    apply Subtype.ext
    apply MvPolynomial.funext
    intro x
    change eval x P.val = eval x 0
    rw [map_zero]
    exact h x
  let L := Submodule.span ℤ (Set.range v)
  let N := L.toAddSubgroup.index
  refine ⟨N,Nat.pos_of_ne_zero (separating_index v hv),?_⟩
  intro P hd q hq α
  let x : W := ⟨P,(mem_restrictTotalDegree _ _ _).mpr hd⟩
  let c : Dual ℤ W := (lcoeff ℤ α).comp W.subtype
  have hl : N • c ∈ L := L.toAddSubgroup.nsmul_index_mem c
  have hh : ∀ f ∈ L,q ∣ f x := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem y hy => obtain ⟨t,rfl⟩ := hy; exact hq t
    | zero => exact dvd_zero _
    | add f g _ _ hf hg => exact dvd_add hf hg
    | smul a f _ hf => exact dvd_mul_of_dvd_right hf a
  have hm := hh _ hl
  rw [← natCast_zsmul c N,LinearMap.smul_apply,smul_eq_mul] at hm
  exact hm

end
end Matrices.LocalOrder
