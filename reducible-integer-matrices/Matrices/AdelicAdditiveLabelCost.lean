module

public import Matrices.AdelicAdditiveLabelFrame

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Polynomial
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [NumberField K] {N D q n r a b : ℕ} {R T : ℝ}

theorem PhysicalEdge.square_of_split
    (e : Fin n ≃ Fin a × FiniteIndex K) (B : Matrix (Fin n) (Fin n) ℚ)
    (p : ℤ[X]) (hs : (p.map (Int.castRingHom ℚ)).Separable)
    (hB : aeval B (p.map (Int.castRingHom ℚ)) = 0)
    (t : PowerBasis ℚ K)
    (hu : ∀ x,rationalCoords e (B *ᵥ x) = t.gen • rationalCoords e x)
    (U : RationalBlockSplit K a a (splitDim B B) n n)
    (hU : ∀ y, (U y : Matrix (Fin n) (Fin n) ℚ) =
      restrictEntries (rationalCoords e) (rationalCoords e) y.1 + (rangeCoordinates B B y.2).val)
    (g h : LayerGroup n)
    (hn : n ≤ N) (hq : 0 < q) (hqT : (q:ℝ) ≤ T^D) (hp : p.natDegree ≤ N)
    (hcoeff : ∀ i,|(p.coeff i : ℝ)| ≤ T^D)
    (hg : LayerTest B T g) (hh : LayerTest B T h)
    (hgr : Representative q g) (hhr : Representative q h) :
    PhysicalEdge N D R T K a (chainBand K a R T) (physicalKernel U g h T) := by
  have he (X : Rect a a K) : U (X,0) =
      restrictEntries (rationalCoords e) (rationalCoords e) X := by
    have hh := hU (X,0)
    rw [map_zero,Submodule.coe_zero,add_zero] at hh
    exact hh
  refine PhysicalEdge.square ⟨e,B,p,hs,hB,U,he,?_,?_⟩ g h hn hq hqT hp hcoeff hg hh hgr hhr
  · intro X
    rw [he,←restrictEntries_range (rationalCoords e) (rationalCoords e) t hu hu]
    exact ⟨X,rfl⟩
  · intro z
    have hh := hU (0,z)
    erw [map_zero (restrictEntries (rationalCoords e) (rationalCoords e)),zero_add] at hh
    rw [hh]
    exact (rangeCoordinates B B z).property

namespace Factors
variable (F : Factors n r) (w : Columns n r)
  {s t : Fin (countActive w)}

theorem labelCost_frames (he : primary w s = primary w t)
    (u : (Fin (F.dims w s) → ℚ) ≃ₗ[ℚ] (Fin a → K))
    (v : (Fin (F.dims w t) → ℚ) ≃ₗ[ℚ] (Fin b → K))
    (p : PowerBasis ℚ K)
    (hu : ∀ x,u (F.standardBlock w s *ᵥ x) = p.gen • u x)
    (hv : ∀ x,v (F.standardBlock w t *ᵥ x) = p.gen • v x)
    (U : RationalBlockSplit K a b (splitDim (F.standardBlock w s) (F.standardBlock w t))
      (F.dims w s) (F.dims w t))
    (hU : ∀ y, (U y : Matrix (Fin (F.dims w s)) (Fin (F.dims w t)) ℚ) =
      restrictEntries u v y.1 + (rangeCoordinates (F.standardBlock w s) (F.standardBlock w t) y.2).val)
    (g : LayerGroup (F.dims w s)) (h : LayerGroup (F.dims w t)) (T : ℝ) :
    F.labelCost w s t g h T = physicalJac g h *
      ∑' M : RationalFrame K a b, adjacentMean (F.standardBlock w s) (F.standardBlock w t)
        (Matrix.of (U (M.val,0))) (physicalTest g h T ∘ physicalSplit) := by
  obtain ⟨e,he⟩ := F.labelFrame_exists w he u v p hu hv
  unfold labelCost
  rw [←e.tsum_eq]
  apply congrArg (physicalJac g h * ·)
  apply tsum_congr
  intro M
  have hm := hU (M.val,0)
  rw [map_zero,Submodule.coe_zero,add_zero] at hm
  rw [he,← hm]
  rfl

end Factors
end
end Matrices.Prescribed
