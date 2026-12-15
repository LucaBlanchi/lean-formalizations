module

public import Matrices.AdelicAdditiveLabelCost

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Polynomial
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {n m a b N D q : ℕ} {R T : ℝ}

def IsFrameCost (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ)
    (cost : LayerGroup n → LayerGroup m → ℝ → ℝ≥0∞) :=
  ∀ (K : Type) [Field K] [NumberField K] {a b : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K) (f : Fin m ≃ Fin b × FiniteIndex K)
    (p : PowerBasis ℚ K),
    (∀ x,rationalCoords e (B *ᵥ x) = p.gen • rationalCoords e x) →
    (∀ x,rationalCoords f (C *ᵥ x) = p.gen • rationalCoords f x) →
    ∀ U : RationalBlockSplit K a b (splitDim B C) n m,
    (∀ y, (U y : Matrix (Fin n) (Fin m) ℚ) =
      restrictEntries (rationalCoords e) (rationalCoords f) y.1 + (rangeCoordinates B C y.2).val) →
    ∀ (g : LayerGroup n) (h : LayerGroup m) (T : ℝ),
    cost g h T = physicalJac g h *
      ∑' M : RationalFrame K a b, adjacentMean B C
        (Matrix.of (U (M.val,0))) (physicalTest g h T ∘ physicalSplit)

theorem Factors.isFrameCost {r : ℕ} (F : Factors n r) (w : Columns n r)
    {s t : Fin (countActive w)} (he : primary w s = primary w t) :
    IsFrameCost (F.standardBlock w s) (F.standardBlock w t) (F.labelCost w s t) := by
  intro K _ _ a b e f
  exact F.labelCost_frames w he (rationalCoords e) (rationalCoords f)

variable {p : ℚ[X]} [Fact (Irreducible p)] (hm : p.Monic)

theorem root_edge_compatible (hba : b ≤ a) (hn : p.natDegree*a ≤ N)
    (g : LayerGroup (p.natDegree*a)) (h : LayerGroup (p.natDegree*b))
    (hhg : LayerTest (standardRoot hm a) T g) (hhh : LayerTest (standardRoot hm b) T h)
    (hq : 0 < q) (hqT : (q:ℝ) ≤ T^D) (hgr : Representative q g) (hhr : Representative q h)
    (P : ℤ[X]) (hP : P.map (Int.castRingHom ℚ) = p)
    (hp : P.natDegree ≤ N) (hcoeff : ∀ i,|(P.coeff i : ℝ)| ≤ T^D)
    (U : RationalBlockSplit (AdjoinRoot p) a b (splitDim (standardRoot hm a) (standardRoot hm b))
       (p.natDegree*a) (p.natDegree*b))
    (hU : ∀ y, (U y : Matrix (Fin (p.natDegree*a)) (Fin (p.natDegree*b)) ℚ) =
      restrictEntries (rationalCoords (rootIndices hm a)) (rationalCoords (rootIndices hm b)) y.1 +
        (rangeCoordinates (standardRoot hm a) (standardRoot hm b) y.2).val) :
    PhysicalEdge N D R T (AdjoinRoot p) a (chainBand (AdjoinRoot p) b R T)
      (physicalKernel U g h T) := by
  rcases hba.eq_or_lt with he|hl
  · subst b
    apply PhysicalEdge.square_of_split (rootIndices hm a) (standardRoot hm a) P _ _
      (AdjoinRoot.powerBasis hm.ne_zero) (standardRoot_apply hm a) U hU g h hn hq hqT hp hcoeff hhg hhh hgr hhr
    · rw [hP]
      exact (Fact.out : Irreducible p).separable
    · rw [hP]
      exact standardRoot_zero _ _
  · exact PhysicalEdge.rectangular hl U _ _

end
end Matrices.Prescribed
