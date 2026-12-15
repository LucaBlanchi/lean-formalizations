module

public import Matrices.CentralizerSquareSupport

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module Filter
open scoped ENNReal Classical
noncomputable section

def squareBudget (N D : ℕ) (B : ℝ) :=
  max (D:ℝ) (max (D + SquareData.archCost N D : ℕ)
    ((D + SquareData.archCost N D : ℕ) * (N:ℝ) + SquareData.archCost N D + 2*B)) + 1

theorem physical_square_eventually (N D : ℕ) (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K]
      {a n d q : ℕ} (H : SquareData K a n d)
      (g h : LayerGroup n) (y : AdelicGL K a),
      n ≤ N → 0 < q → (q:ℝ) ≤ T^D → H.p.natDegree ≤ N →
      (∀ k,|(H.p.coeff k : ℝ)| ≤ T^D) →
      LayerTest H.B T g → LayerTest H.B T h → Representative q g → Representative q h →
      adelicAdditiveModule y ≤ T^B →
      ∫⁻ x in centralizerCell K a ∩ {x | adelicAdditiveModule x ∈ Set.Icc (T^(-B)) (T^B)},
        ENNReal.ofReal (adelicAdditiveModule x / adelicAdditiveModule y)^a *
          (∑' z : GL (Fin a) K, physicalDensity H.U g h T
            (x * principalGLMap (𝓞 K) K a z * y⁻¹).val) ∂canonicalAdelicHaar K a ≤
        adelicSqrtDiscr K ^ (a^2) *
          ENNReal.ofReal ((2*squareBudget N D B*Real.log T)^(6*finrank ℚ K*a)) := by
  let L := squareBudget N D B
  have hL : 0 < L := by
    unfold L squareBudget
    exact add_pos_of_nonneg_of_pos ((Nat.cast_nonneg D).trans (le_max_left _ _)) one_pos
  filter_upwards [centralizer_tame_square_eventually hL,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((N:ℝ)+1),eventually_ge_atTop (2*(N:ℝ))] with T ht hT hN h2
  intro K _ _ a n d q H g h y hn hq hqT hd hp hg hh hgr hhr hy
  have hnr : (n:ℝ) ≤ N := by exact_mod_cast hn
  have he : a*finrank ℚ K = n := by
    simpa [FiniteIndex] using (Fintype.card_congr H.e).symm
  have hL' : max (D:ℝ) (max (D + SquareData.archCost N D : ℕ)
      ((D + SquareData.archCost N D : ℕ) * (N:ℝ) + SquareData.archCost N D + 2*B)) ≤ L :=
    le_add_of_nonneg_right zero_le_one
  refine ht K a y (SquareData.archCost N D) B (D+SquareData.archCost N D : ℕ) ?_ hy
    (physicalDensity H.U g h T) (physicalDensity_measurable ..) ?_ ?_
    (physicalDensity_probability _ _ _ (zero_lt_one.trans_le hT)).le
  · rw [he]
    refine le_trans ?_ ((le_max_right _ _).trans hL')
    gcongr
  · intro x hx
    obtain ⟨z,hz⟩ := physicalDensity_support H.U hx
    exact H.physical_support hq hqT hg hh hgr hhr hn hT hN (by linarith) hd hp x z hz
  · have hb : (q:ℝ) ≤ T^L := by
      apply hqT.trans
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hT ((le_max_left _ _).trans hL')
    intro A X Y hX hY heq
    unfold physicalDensity
    exact congrArg (_ * ·) (blockDensity_tame H.e H.U H.first hq hb
      (physicalTest_invariant hgr hhr T) A X Y hX hY heq)

end
end Matrices.Prescribed
