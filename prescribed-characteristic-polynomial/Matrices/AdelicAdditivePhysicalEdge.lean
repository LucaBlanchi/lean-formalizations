module

public import Matrices.AdelicAdditiveEdge
public import Matrices.AdelicAdditivePhysicalTheta
public import Matrices.CentralizerSquareMean

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Filter
open scoped ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

def physicalKernel (U : RationalBlockSplit K a b d n m) (g : LayerGroup n) (h : LayerGroup m)
    (T : ℝ) (x : AdelicGL K a) (y : AdelicGL K b) :=
  rectangularSum x y (fun X => physicalDensity U g h T X)

theorem physicalKernel_measurable (U : RationalBlockSplit K a b d n m) (g : LayerGroup n)
    (h : LayerGroup m) (T : ℝ) : Measurable (Function.uncurry (physicalKernel U g h T)) :=
  rectangularSum_measurable (physicalDensity_measurable U g h T)

theorem physicalJac_mass_mul (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) (c : ℝ≥0∞) :
    physicalJac g h * (physicalMass g h T * c) = ENNReal.ofReal (2*T)^(n*m) * c := by
  rw [← mul_assoc,physicalMass,← physicalBlock_integral,physicalJac_integral]

inductive PhysicalEdge (N D : ℕ) (B T : ℝ) (K : Type) [Field K] [NumberField K] (a : ℕ) :
    ∀ {Y : Type} [MeasurableSpace Y], Set Y → (AdelicGL K a → Y → ℝ≥0∞) → Prop
  | boundary {Y : Type} [MeasurableSpace Y] (S : Set Y) :
      PhysicalEdge N D B T K a S (fun _ _ => 1)
  | rectangular {b d n m : ℕ} (hba : b < a) (U : RationalBlockSplit K a b d n m)
      (g : LayerGroup n) (h : LayerGroup m) :
      PhysicalEdge N D B T K a (chainBand K b B T) (physicalKernel U g h T)
  | square {n d q : ℕ} (H : SquareData K a n d) (g h : LayerGroup n)
      (hn : n ≤ N) (hq : 0 < q) (hqT : (q:ℝ) ≤ T^D) (hp : H.p.natDegree ≤ N)
      (hcoeff : ∀ i,|(H.p.coeff i : ℝ)| ≤ T^D)
      (hg : LayerTest H.B T g) (hh : LayerTest H.B T h)
      (hgr : Representative q g) (hhr : Representative q h) :
      PhysicalEdge N D B T K a (chainBand K a B T) (physicalKernel H.U g h T)

variable {N D : ℕ} {B T : ℝ}

theorem PhysicalEdge.measurable {Y : Type} [MeasurableSpace Y] {S : Set Y}
    {F : AdelicGL K a → Y → ℝ≥0∞}
    (h : PhysicalEdge N D B T K a S F) : Measurable (Function.uncurry F) := by
  cases h with
  | boundary => exact measurable_const
  | rectangular => exact physicalKernel_measurable _ _ _ _
  | square => exact physicalKernel_measurable _ _ _ _

theorem squareBudget_pos (N D : ℕ) (B : ℝ) : 0 < squareBudget N D B :=
  add_pos_of_nonneg_of_pos ((Nat.cast_nonneg D).trans (le_max_left _ _)) one_pos

theorem physical_edge_bound (N D : ℕ) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K]
      {a : ℕ}, 0 < a → a ≤ N → Module.finrank ℚ K ≤ N →
      2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal (T^(squareBudget N D B)) →
      ∀ {Y : Type} [MeasurableSpace Y] {S : Set Y} {F : AdelicGL K a → Y → ℝ≥0∞},
      PhysicalEdge N D B T K a S F → ∀ y ∈ S,
      (∫⁻ x in chainBand K a B T, F x y ∂canonicalAdelicHaar K a) ≤
        chainFactor N (squareBudget N D B) B T * adelicSqrtDiscr K ^ (a^2) := by
  have hL := squareBudget_pos N D B
  filter_upwards [chain_terminal.{0} hL hB, chain_unequal.{0} hL hB,
      physical_square_eventually N D B, eventually_ge_atTop (Real.exp 1)] with T ht hu he hT
  intro K _ _ a hp hm hk hd Y _ S F h
  cases h with
  | boundary =>
    intro y _
    rw [setLIntegral_const,one_mul]
    exact ht K hp hm hk hd
  | rectangular ha U g h =>
    intro y _
    exact hu K ha hm hk hd y _ (physicalDensity_measurable U g h T)
      (physicalDensity_probability U g h ((Real.exp_pos _).trans_le hT)).le
  | square H g h hn hq hqT hdeg hc hg hh hgr hhr =>
    intro y hy
    simp_rw [physicalKernel,rectangularSum_square]
    apply (he K H g h y hn hq hqT hdeg hc hg hh hgr hhr hy.2.2).trans
    rw [mul_comm]
    exact mul_le_mul_left (squareCost_le_chain hk hm hL B hT) _

end
end Matrices.Prescribed
