module

public import Matrices.AdelicAdditiveFrameCost
public import Matrices.CentralizerAction

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Polynomial
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
variable {a b N D q : ℕ} {R T : ℝ}


variable {p p' : ℚ[X]} [Fact (Irreducible p)] [Fact (Irreducible p')]

theorem root_primary_edge (hm : p.Monic) (hm' : p'.Monic) (he : p = p')
    (hba : b ≤ a) (hn : p.natDegree*a ≤ N)
    (g : LayerGroup (p.natDegree*a)) (h : LayerGroup (p'.natDegree*b))
    (hhg : LayerTest (standardRoot hm a) T g) (hhh : LayerTest (standardRoot hm' b) T h)
    (hq : 0 < q) (hqT : (q:ℝ) ≤ T^D) (hgr : Representative q g) (hhr : Representative q h)
    (P : ℤ[X]) (hP : P.map (Int.castRingHom ℚ) = p)
    (hp : P.natDegree ≤ N) (hcoeff : ∀ i,|(P.coeff i : ℝ)| ≤ T^D)
    (hT : 0 < T)
    (cost : LayerGroup (p.natDegree*a) → LayerGroup (p'.natDegree*b) → ℝ → ℝ≥0∞)
    (hc : IsFrameCost (standardRoot hm a) (standardRoot hm' b) cost) :
    ∃ G : AdelicGL (AdjoinRoot p) a → AdelicGL (AdjoinRoot p') b → ℝ≥0∞,
      PhysicalEdge N D R T (AdjoinRoot p) a (chainBand (AdjoinRoot p') b R T) G ∧
      ∀ x y, cost (g * layerAction (rootIndices hm a) x) (h * layerAction (rootIndices hm' b) y) T =
        ENNReal.ofReal (2*T)^((p.natDegree*a)*(p'.natDegree*b)) * G x y := by
  subst p'
  let u := rootIndices hm a
  let v := rootIndices hm b
  let t := AdjoinRoot.powerBasis hm.ne_zero
  have hu : ∀ x, rationalCoords u (standardRoot hm a *ᵥ x) = t.gen • rationalCoords u x :=
    standardRoot_apply hm a
  have hv : ∀ x, rationalCoords v (standardRoot hm b *ᵥ x) = t.gen • rationalCoords v x :=
    standardRoot_apply hm b
  obtain ⟨U,hU⟩ := exists_interSplit (rationalCoords u) (rationalCoords v)
    (Fact.out : Irreducible p).separable (standardRoot_zero hm a) (standardRoot_zero hm b)
    t hu hv
  refine ⟨physicalKernel U g h T,root_edge_compatible hm hba hn g h hhg hhh hq hqT hgr hhr
    P hP hp hcoeff U hU,fun x y => ?_⟩
  rw [hc _ u v t hu hv U hU]
  have hx := physical_adjacent_sum (standardRoot hm a) (standardRoot hm b) u v t.gen
    hu hv U hU g h x y hT
  exact (congrArg (physicalJac (g * layerAction u x) (h * layerAction v y) * ·) hx).trans
    (physicalJac_mass_mul _ _ _ _)

end
end Matrices.Prescribed
