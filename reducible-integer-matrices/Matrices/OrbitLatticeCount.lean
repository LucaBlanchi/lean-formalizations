module

public import Matrices.CountMinima
public import Matrices.MinimaProduct
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (Γ : Submodule ℤ E) {v : Fin d → E} {L : ℝ}

theorem successive_of_orbit (hL : 1 ≤ L) (hv : LinearIndependent ℝ v)
    (hΓ : ∀ i, v i ∈ Γ) (h : ∀ i, ‖v i‖ ≤ L ^ (i.val+1)) (j : Fin d) :
    successive Γ j.val ≤ L ^ (j.val+1) := by
  let ι := Fin.castLE j.isLt
  have hi := hv.comp ι (Fin.castLE_injective j.isLt)
  apply csInf_le
  · exact ⟨0,fun _ hr => hr.1⟩
  refine ⟨pow_nonneg (zero_le_one.trans hL) _, ?_⟩
  refine le_trans (le_of_eq ((finrank_span_eq_card hi).trans (Fintype.card_fin _)).symm) ?_
  apply finrank_mono
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨hΓ _, (h _).trans (pow_le_pow_right₀ hL (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)))⟩

def orbitCountConstant (d : ℕ) : ℝ :=
  ((2:ℝ)^d)^d * (1 + 2 * (d * (2:ℝ)^d * 2^d))^d

theorem count_orbit_lattice [MeasurableSpace E] [BorelSpace E] [DiscreteTopology Γ]
    (hd : finrank ℝ E = d) (hL : 1 ≤ L) (hv : LinearIndependent ℝ v)
    (hΓ : ∀ i, v i ∈ Γ) (h : ∀ i, ‖v i‖ ≤ L ^ (i.val+1))
    (s : Finset E) (hs : ∀ x ∈ s, x ∈ Γ ∧ ‖x‖ ≤ L) :
    ZLattice.covolume Γ * (s.card : ℝ) ≤ orbitCountConstant d * L ^ (d + d*(d-1)/2) := by
  have hf : span ℝ (Γ : Set E) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, hd, ← Fintype.card_fin d, ← finrank_span_eq_card hv]
    exact finrank_mono (span_mono (Set.range_subset_iff.mpr hΓ))
  have : IsZLattice ℝ Γ := ⟨hf⟩
  obtain ⟨a,w,u,hr,ha,hg⟩ := exists_reduced_frame Γ hf hd
  have hp (i : Fin d) : 0 < successive Γ i.val := by
    have hh := (hr.minima ha i).1
    rw [hg] at hh
    exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr (hr.nz _)) (by positivity)) hh
  have hL0 := zero_le_one.trans hL
  have hc := hr.count_points_minima ha hL0 s (by rwa [hg])
  rw [hg] at hc
  have hm := (div_le_iff₀ (by positivity)).mp (minima_product Γ hf hd).1
  have hp' : (∏ i : Fin d, successive Γ i.val) * (∏ i : Fin d, max 1 (L / successive Γ i.val))
      ≤ L ^ (d + d*(d-1)/2) := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ ≤ ∏ i : Fin d, L ^ (i.val+1) := by
        refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hp i).le (by positivity)) ?_
        intro i _
        rw [mul_max_of_nonneg _ _ (hp i).le, mul_one, mul_div_cancel₀ _ (hp i).ne']
        exact max_le (successive_of_orbit Γ hL hv hΓ h i)
          (le_self_pow₀ hL (Nat.succ_ne_zero _))
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
          (fun i => i), Finset.sum_range_id]
        simp [add_comm]
  refine (mul_le_mul hm hc (Nat.cast_nonneg _) ((ZLattice.covolume_pos Γ volume).le.trans hm)).trans ?_
  unfold orbitCountConstant
  exact (le_of_eq (by ac_rfl)).trans (mul_le_mul_of_nonneg_left hp' (by positivity))

end
end Matrices
