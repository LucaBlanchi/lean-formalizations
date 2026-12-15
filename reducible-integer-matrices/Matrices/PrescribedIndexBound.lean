module

public import Matrices.PrescribedRoot
public import Matrices.FactorCoefficientBound

@[expose] public section

namespace Matrices.Prescribed

open Finset Polynomial Module

variable {n : ℕ} {p : ℚ[X]} [Fact (Irreducible p)] {T : ℝ} {A : Mat n}

theorem conjugate_bound (ha : InRegion .box T A) (hf : p ∣ A.charpoly)
    (φ : AdjoinRoot p →ₐ[ℚ] ℂ) : ‖φ (AdjoinRoot.root p)‖ ≤ n*T := by
  let B := A.map (algebraMap ℚ ℂ)
  have he : Module.End.HasEigenvalue B.toLin' (φ (AdjoinRoot.root p)) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin',
      show B.charpoly = _ from A.charpoly_map (algebraMap ℚ ℂ)]
    apply IsRoot.dvd _ (Polynomial.map_dvd _ hf)
    rw [IsRoot.def,eval_map_algebraMap]
    exact AdjoinRoot.aeval_algHom_eq_zero p φ
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  rw [mem_closedBall_iff_norm] at hi
  calc
    _ ≤ ‖φ (AdjoinRoot.root p) - B i i‖ + ‖B i i‖ := norm_le_norm_sub_add _ _
    _ ≤ (∑ j ∈ univ.erase i, ‖B i j‖) + ‖B i i‖ := add_le_add_left hi _
    _ = ∑ j, ‖B i j‖ := sum_erase_add _ _ (mem_univ i)
    _ ≤ ∑ _ : Fin n,T := sum_le_sum fun j _ => by
      obtain ⟨z,hz,hb⟩ := ha.1 i j
      change ‖algebraMap ℚ ℂ (A i j)‖ ≤ _
      rw [hz,map_intCast,Complex.norm_intCast]
      exact hb
    _ = _ := by simp

theorem discriminant_bound (hm : p.Monic) (ha : InRegion .box T A) (hf : p ∣ A.charpoly)
    (ht : 1 ≤ T) :
    ‖algebraMap ℚ ℂ (Algebra.discr ℚ (AdjoinRoot.powerBasis hm.ne_zero).basis)‖ ≤
      ((2*n+1 : ℝ)*T)^(2*n*n) := by
  classical
  let b := AdjoinRoot.powerBasis hm.ne_zero
  have hd : b.dim ≤ n := by
    change p.natDegree ≤ n
    simpa using natDegree_le_of_dvd hf A.charpoly_monic.ne_zero
  let e : Fin b.dim ≃ (AdjoinRoot p →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,AlgHom.card,b.finrank])
  let X := (2*n+1 : ℝ)*T
  have hx : 1 ≤ X :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) ht
  have hb (i : Fin b.dim) : ‖e i b.gen‖ ≤ n*T := conjugate_bound ha hf (e i)
  have hu (i j : Fin b.dim) : ‖e j b.gen - e i b.gen‖ ≤ X := by
    refine (norm_sub_le _ _).trans ?_
    unfold X
    linarith [hb i,hb j]
  change ‖algebraMap ℚ ℂ (Algebra.discr ℚ b.basis)‖ ≤ X^(2*n*n)
  refine (congrArg (fun z : ℂ => ‖z‖) (Algebra.discr_powerBasis_eq_prod ℚ ℂ b e)).trans_le ?_
  rw [norm_prod,pow_mul]
  have h₁ (i : Fin b.dim) : ‖∏ j ∈ Ioi i,(e j b.gen - e i b.gen)^2‖ ≤ X^(2*n) := by
    rw [norm_prod,pow_mul]
    have hsq (j : Fin b.dim) : ‖(e j b.gen - e i b.gen)^2‖ ≤ X^2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu i j) 2
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hsq j)).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ (one_le_pow₀ hx) ((card_le_univ _).trans
      ((Fintype.card_fin _).le.trans hd))
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h₁ i)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ (one_le_pow₀ hx) hd

theorem index_bound (hm : p.Monic) (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p)
    (ha : InRegion .box T A) (hf : p ∣ A.charpoly) (ht : 1 ≤ T) :
    (orderIndex p : ℝ) ≤ ((2*n+1 : ℝ)*T)^(2*n*n) := by
  have hd := discriminant_bound hm ha hf ht
  rw [power_discr hm hi,map_mul,map_pow,map_natCast,map_intCast,norm_mul,norm_pow,
    Complex.norm_natCast,Complex.norm_intCast] at hd
  have h₁ : 1 ≤ |(NumberField.discr (AdjoinRoot p) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero _)
  have h₂ : (1:ℝ) ≤ orderIndex p := by exact_mod_cast orderIndex_pos hm hi
  exact ((le_self_pow₀ h₂ (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_right (sq_nonneg _) h₁)).trans hd

end Matrices.Prescribed
