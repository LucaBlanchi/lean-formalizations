module

public import Matrices.GraphIntegral

@[expose] public section


namespace Matrices
open Module

variable {l k Q : ℕ} {a : Fin (l+1) → ℝ} {d : Fin (k+1) → ℝ}
    (ha : ∀ i, 0 < a i) (hd : ∀ j, 0 < d j) (p : GraphFamily a d Q)

include ha hd in
theorem graphMatrix_entry (i : Fin (l+1)) (j : Fin (k+1)) :
    |(graphMatrix a d Q p i j : ℝ)| * a i ≤ a i + d j := by
  have hn : 0 < p.1.val := (Finset.mem_Icc.mp p.1.property).1
  have : NeZero p.1.val := ⟨hn.ne'⟩
  let m := (graphResidue p.2.1 i j).val
  have hm : (m : ℝ) / p.1.val < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (ZMod.val_lt (graphResidue p.2.1 i j))
  obtain ⟨hz,hz'⟩ := graphTranslation_bounds a d ha hd p.2.2 i j
  simp only [graphMatrix, graphRational, Matrix.of_apply, Rat.cast_add, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_intCast]
  rw [abs_of_nonneg (add_nonneg (by positivity) hz), add_mul]
  exact add_le_add (mul_le_of_le_one_left (ha i).le hm.le) ((le_div_iff₀ (ha i)).mp hz')

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (Fin (l+1) ⊕ Fin (k+1)) ℝ E) {R : ℝ}
    (hR : 0 ≤ R) (hu : ∀ i, ‖b (.inl i)‖ ≤ R * a i)
    (hv : ∀ j, ‖b (.inr j)‖ ≤ R * d j) (hc : ∀ i j, a i ≤ R * d j)

include ha hd hR hu hv hc in
theorem graphColumn_norm (j : Fin (k+1)) :
    ‖graphColumn b (graphMatrix a d Q p) j‖ ≤
      (R + (l+1 : ℝ) * (R * (R+1))) * d j := by
  rw [graphColumn]
  refine (norm_add_le _ _).trans ((add_le_add (hv j) (norm_sum_le _ _)).trans ?_)
  rw [add_mul, mul_assoc ((l:ℝ)+1)]
  apply add_le_add le_rfl
  have he : ((l:ℝ)+1) * (R * (R+1) * d j) = ∑ _i : Fin (l+1), R * (R+1) * d j := by simp
  rw [he]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)).trans ?_
  rw [mul_left_comm, mul_assoc R (R+1), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left
    ((graphMatrix_entry ha hd p i j).trans (add_le_add (hc i j) le_rfl)) hR

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] (hb : ∀ i, b i ∈ L)

include ha hd hR hu hv hc hb in
theorem graphMatrix_covolume :
    ZLattice.covolume (L.comap ((graphSpace b (graphMatrix a d Q p)).subtype.restrictScalars ℤ)) ≤
      (p.1.val : ℝ) * ((R + (l+1 : ℝ) * (R * (R+1)))^(k+1) * ∏ j, d j) := by
  have hn : 0 < p.1.val := (Finset.mem_Icc.mp p.1.property).1
  have : NeZero p.1.val := ⟨hn.ne'⟩
  obtain ⟨B,hB,N,hN⟩ := graphRational_integral_basis p.2.1 (graphTranslation a d p.2.2)
  have he := graphSpace_covolume b (graphMatrix a d Q p) L hb B N
    (by rw [hB]; positivity) hN
  rw [hB, Int.cast_natCast, Nat.abs_cast] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
      (fun j _ => graphColumn_norm ha hd p b hR hu hv hc j)

end Matrices
