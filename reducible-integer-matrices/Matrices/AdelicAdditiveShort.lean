module

public import Matrices.AdelicAdditiveBox
public import Matrices.AdelicAdditiveModulus

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveRadius (K : Type*) [Field K] [NumberField K] : ℝ≥0 :=
  (2 * NNReal.sqrt ‖NumberField.discr K‖₊) ^ ((Module.finrank ℚ K : ℝ)⁻¹)

theorem additiveRadius_volume (K : Type*) [Field K] [NumberField K] :
    2 ≤ additiveAdeleHaar (𝓞 K) K (additiveBox K (additiveRadius K)) := by
  refine le_trans ?_ (additiveBox_bound K _)
  rw [← ENNReal.coe_pow,additiveRadius,NNReal.rpow_inv_natCast_pow _
    (Module.finrank_pos (R:=ℚ) (M:=K)).ne',ENNReal.coe_mul,ENNReal.coe_ofNat,
    mul_left_comm,← show adelicSqrtDiscr K = (↑(NNReal.sqrt ‖NumberField.discr K‖₊):ℝ≥0∞) from rfl,ENNReal.inv_mul_cancel (adelicSqrtDiscr_ne_zero K)
      (adelicSqrtDiscr_ne_top K),mul_one]

theorem adelic_short_vector (hn : 0 < n) (g : AdelicGL K n)
    (ht : adelicAdditiveModule g < 2) :
    ∃ a : Fin n → K, a ≠ 0 ∧ ∀ i, (g.val *ᵥ adelicDiagonalVector a) i ∈
      additiveBox K (2 * additiveRadius K) := by
  let S : Set (AdelicVector K n) := Set.pi Set.univ (fun _ => additiveBox K (additiveRadius K))
  have hs : MeasurableSet S := exactCell_product_measurable (Fin n) (additiveBox_measurable K _)
  have he : adelicImageVolume g < 2 := by
    apply (ENNReal.toReal_lt_toReal (adelicImageVolume_ne_top g) (by norm_num)).mp
    simpa using (show (adelicImageVolume g).toReal < 2 from ht)
  have hv : 2 ≤ adelicVectorHaar K n S := by
    unfold S
    rw [adelicVectorHaar,Measure.pi_pi,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    exact (le_self_pow₀ (by norm_num : (1:ℝ≥0∞) ≤ 2) hn.ne').trans
      (pow_le_pow_left' (additiveRadius_volume K) _)
  obtain ⟨a,ha,x,hx,y,hy,heq⟩ := adelicVector_blichfeldt g S hs (he.trans_le hv)
  refine ⟨a,ha,fun i => ?_⟩
  rw [heq]
  exact additiveBox_sub K (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))

end
end Matrices
