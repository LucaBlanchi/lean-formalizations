module

public import Matrices.AdelicAdditiveProfileEdge

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix Polynomial Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
attribute [local instance] factRoot

theorem profile_chain_eventually (n D : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ L : ℝ in atTop, ∀ {r : ℕ} (F : Factors n r) (w : Columns n r)
      {T : ℝ}, F.Inputs w T → 0 < countActive w →
      (∀ i, 2^(Module.finrank ℚ (F.profileField w i)+1)*adelicSqrtDiscr (F.profileField w i) ≤
        ENNReal.ofReal (L^(squareBudget n D R))) →
      ∀ q : Fin r → ℕ, (∀ i, 0 < q i) → (∀ i, (q i:ℝ) ≤ L^D) →
      (∀ i, ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = F.p i ∧ P.natDegree ≤ n ∧
        ∀ k,|(P.coeff k : ℝ)| ≤ L^D) →
      ∀ g : Layers (F.dims w), (∀ i, LayerTest (F.standardBlock w i) L (g i)) →
      (∀ i, Representative (q (primary w i)) (g i)) →
    (∫⁻ x in Set.univ.pi (fun i => chainBand (F.profileField w i) (length w i) R L),
        adelicJac (F.dims w) (liftedLayers (F.profileIndices w) g x) *
        (∫⁻ u in adelicUnipotentCell ℚ (F.dims w), ∑' M : F.AllowedMatrix w,
          F.offWeight w L (liftedLayers (F.profileIndices w) g x) u M.val
          ∂adelicUnipotentHaar ℚ (F.dims w))
        ∂Measure.pi (fun i => canonicalAdelicHaar (F.profileField w i) (length w i))) ≤
      ENNReal.ofReal (2*L)^(∑ p : UpperPair (countActive w), F.dims w p.val.1 * F.dims w p.val.2) *
      (chainFactor n (squareBudget n D R) R L ^ countActive w *
        ∏ i, adelicSqrtDiscr (F.profileField w i) ^ (length w i ^ 2)) := by
  filter_upwards [physical_average_eventually n D hR,eventually_gt_atTop (0:ℝ)] with L hav hL
  intro r F w T a hw hd q hq hqL hp g hg hgr
  have hex (i j : Fin (countActive w)) :
      ∃ G : AdelicGL (F.profileField w i) (length w i) →
        AdelicGL (F.profileField w j) (length w j) → ℝ≥0∞, j.val=i.val+1 →
        PhysicalEdge n D R L (F.profileField w i) (length w i)
          (chainBand (F.profileField w j) (length w j) R L) G ∧
        ∀ x y, F.labelCost w i j (g i * layerAction (F.profileIndices w i) x)
          (g j * layerAction (F.profileIndices w j) y) L =
          ENNReal.ofReal (2*L)^(F.dims w i * F.dims w j) * G x y := by
    by_cases h : j.val = i.val+1
    · obtain ⟨G,hG⟩ := F.profile_edge (R:=R) w a h q hq hqL hp hL g hg hgr
      exact ⟨G,fun _ => hG⟩
    · exact ⟨fun _ _ => 1,fun e => (h e).elim⟩
  choose G hG using hex
  have hdim (i) : F.dims w i ≤ n := (Finset.single_le_sum (f:=F.dims w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (inputs_size a)
  have hm (i) : length w i ≤ n :=
    (Nat.le_mul_of_pos_left _ (F.irred _).natDegree_pos).trans (hdim i)
  have hk (i) : Module.finrank ℚ (F.profileField w i) ≤ n := by
    unfold profileField
    rw [(AdjoinRoot.powerBasis (F.monic (primary w i)).ne_zero).finrank]
    exact (Nat.le_mul_of_pos_right _ (length_pos w i)).trans (hdim i)
  apply le_trans _ (mul_le_mul_right (hav hw _ _ (length_pos w) hm hk hd G
    (fun i j e => (hG i j e).1)) _)
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro x
  exact F.offWeight_majorize w a hw _ L (fun i j => G i j (x i) (x j))
    (fun i j e => ((hG i j e).2 (x i) (x j)).le)

end
end Matrices.Prescribed.Factors
