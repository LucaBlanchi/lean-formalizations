module

public import Matrices.GraphMass
public import Matrices.ProjectedLength

@[expose] public section


namespace Matrices
open Module Submodule
noncomputable section

def graphFrameBound (l k : ℕ) := ((l+k+2 : ℕ) : ℝ) * (2:ℝ)^(l+k+2)
def graphCost (l k : ℕ) := graphFactor l k (graphFrameBound l k)
def graphCutoff (l k : ℕ) := graphCost l k * ((2:ℝ)^(l+k+2))^(k+1)

theorem graphCost_pos (l k : ℕ) : 0 < graphCost l k := by
  unfold graphCost graphFactor graphFrameBound
  positivity

theorem graphCutoff_pos (l k : ℕ) : 0 < graphCutoff l k :=
  mul_pos (graphCost_pos _ _) (by positivity)

/-- A finite family of distinct extensions by k+1 dimensions, with a uniform
height cutoff and a logarithmic lower bound for its weighted mass. -/
theorem rational_graph_extensions {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) (l k Q : ℕ)
    (hdim : finrank ℚ W + (l+k+2) = n) :
    ∃ s : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ U ∈ s, W ≤ U ∧ finrank ℚ U = finrank ℚ W + (k+1) ∧
        rationalHeight U ≤ rationalHeight W * graphCutoff l k * Q) ∧
      Real.log (Q+1) / 2 ≤ graphCost l k ^ (l+k+2) * rationalHeight W ^ (l+1) *
        ∑ U ∈ s, 1 / rationalHeight U ^ (l+k+2) := by
  classical
  let m := (l+1)+(k+1)
  have he : m = l+k+2 := by unfold m; omega
  have hd : finrank ℝ (euclideanSpan W)ᗮ = m := by
    have hh := (euclideanSpan W).finrank_add_finrank_orthogonal
    rw [euclideanSpan_finrank, finrank_euclideanSpace_fin] at hh
    omega
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame (projectedLattice W) (projectedLattice_span W) hd
  let c := basisOfLinearIndependentOfCardEqFinrank' v hv ((Fintype.card_fin m).trans hd.symm)
  have hc : ⇑c = v := by simp [c]
  let e : Fin (l+1) ⊕ Fin (k+1) ≃ Fin m := finSumFinEquiv
  let b := c.reindex e.symm
  have hb (i) : b i = v (e i) := by simp [b, hc]
  have hm (i) : b i ∈ projectedLattice W := by
    rw [hb, ← hs]
    exact subset_span (Set.mem_range_self _)
  let a := fun i : Fin (l+1) => ‖w (e (.inl i))‖
  let d := fun j : Fin (k+1) => ‖w (e (.inr j))‖
  have ha (i) : 0 < a i := norm_pos_iff.mpr (h.nz _)
  have hp (j) : 0 < d j := norm_pos_iff.mpr (h.nz _)
  let R := graphFrameBound l k
  have hr : R = (m:ℝ)*2^m := by rw [he]; rfl
  have hrp : 0 < R := by unfold R graphFrameBound; positivity
  have hu (i) : ‖b (.inl i)‖ ≤ R * a i := by rw [hb,hr]; exact h.norm_v_le _
  have ht (j) : ‖b (.inr j)‖ ≤ R * d j := by rw [hb,hr]; exact h.norm_v_le _
  have hg (i j) : a i ≤ R * d j := by
    have hij : e (.inl i) ≤ e (.inr j) := by
      change i.val ≤ l + 1 + j.val
      omega
    refine (h.norm_w_le hij).trans (mul_le_mul_of_nonneg_right ?_ (hp j).le)
    rw [hr]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : _ ≤ m)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ m by omega)))
  have hvol : (∏ i, a i) * (∏ j, d j) = (rationalHeight W)⁻¹ := by
    rw [← projectedLattice_covolume, h.covolume_eq hv hd hs,
      ← e.prod_comp (fun i => ‖w i‖), Fintype.prod_sum_type]
  let f := graphLift (a := a) (d := d) (Q := Q) W b
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro U hU
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hU
    refine ⟨le_rationalProjectionLift _ _, graphLift_finrank W b hm p,
      (graphLift_height W b hm p ha hp hrp.le hu ht hg).trans ?_⟩
    have hprod : (∏ j, d j) ≤ ((2:ℝ)^(l+k+2))^(k+1) := by
      rw [← he]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => (hp j).le)
          (fun j _ => projected_length W h hs hd (e (.inr j)))
    have hh := rationalHeight_pos W
    have hh' : 0 < graphFactor l k R := graphCost_pos l k
    unfold graphCutoff
    rw [← mul_assoc (rationalHeight W) (graphCost l k)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (mul_pos hh hh').le)
      (Nat.cast_le.mpr (Finset.mem_Icc.mp p.1.property).2)
      (Nat.cast_nonneg _) (by exact mul_nonneg (mul_pos hh hh').le (by positivity))
  · rw [Finset.sum_image (graphLift_injective W b hm).injOn]
    exact graphLift_mass W b Q ha hp hrp hu ht hg hvol hm

end
end Matrices
