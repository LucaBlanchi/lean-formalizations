module

public import Matrices.AdelicAdditivePacking
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveDefect (a b : Fin n) (z : AdelicVector K n) (v : HeightOneSpectrum (𝓞 K)) :
    Set (AdelicVector K n) :=
  Set.pi Set.univ (fun i => if i ∈ ({a,b} : Finset (Fin n)) then
    additiveTile (z i) ∩ additiveSmall v else additiveTile (z i))

theorem additiveDefect_bound {a b : Fin n} (hab : a ≠ b) (z : AdelicVector K n)
    (v : HeightOneSpectrum (𝓞 K)) :
    adelicVectorHaar K n (additiveDefect a b z v) ≤
      ENNReal.ofReal (1 / (v.asIdeal.absNorm : ℝ)^2) := by
  let q := v.asIdeal.absNorm
  have hp : (0:ℝ) < q := by exact_mod_cast lt_trans Nat.zero_lt_one (additiveNorm_gt v)
  rw [adelicVectorHaar,additiveDefect,Measure.pi_pi]
  refine le_trans (b := ∏ i : Fin n, if i ∈ ({a,b} : Finset (Fin n)) then
    (q : ℝ≥0∞)⁻¹ else 1) (Finset.prod_le_prod ?_) ?_
  · intro i _
    split_ifs
    · exact additiveTile_small v _
    · exact (additiveTile_volume _).le
  · rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_pair hab,sq,ENNReal.ofReal_div_of_pos
        (mul_pos hp hp),ENNReal.ofReal_one,ENNReal.ofReal_mul hp.le,ENNReal.ofReal_natCast,
        one_div,ENNReal.mul_inv]
    all_goals simp [q]

theorem additivePrimitive_ae (K : Type*) [Field K] [NumberField K] {a b : Fin n}
    (hab : a ≠ b) :
    ∀ᵐ x ∂adelicVectorHaar K n, ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ¬ (x a ∈ additiveSmall v ∧ x b ∈ additiveSmall v) := by
  have hc := finite_places_countable (𝓞 K) K
  have hh (z : adelicVectorLattice K n) :
      ∀ᵐ x ∂adelicVectorHaar K n, {v | x ∈ additiveDefect a b z.val v}.Finite := by
    apply ae_finite_setOfPred_mem
    apply ne_of_lt
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (additiveDefect_bound hab z.val))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (additiveNorm_summable K)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_all_iff.mpr hh] with x hx
  have he : ExactCell (adelicVectorLattice K n) (adelicVectorCell K n) :=
    exactCell_product (Fin n) (additive_adele_exact (𝓞 K) K)
  obtain ⟨z,hz,_⟩ := he x
  rw [add_comm] at hz
  rw [eventually_cofinite]
  apply (hx z).subset
  intro v hv
  obtain ⟨ha,hb⟩ := not_not.mp hv
  change x ∈ additiveDefect a b z.val v
  intro i _
  have hi : x i ∈ additiveTile (z.val i) := hz i (Set.mem_univ _)
  dsimp only
  split_ifs with h
  · refine ⟨hi,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  · exact hi

end
end Matrices
