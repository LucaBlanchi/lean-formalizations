module

public import Matrices.GraphNorm
public import Matrices.ProjectionLiftHeight

@[expose] public section


namespace Matrices
open Module Submodule
noncomputable section

variable {n l k Q : ℕ} (W : Submodule ℚ (Fin n → ℚ))
    (b : Basis (Fin (l+1) ⊕ Fin (k+1)) ℝ (euclideanSpan W)ᗮ)
    {a : Fin (l+1) → ℝ} {d : Fin (k+1) → ℝ}
    (hb : ∀ i, b i ∈ projectedLattice W) (p : GraphFamily a d Q)

def graphLift := rationalProjectionLift W (graphSpace b (graphMatrix a d Q p))

include hb in
theorem graphLift_full :
    let G := graphSpace b (graphMatrix a d Q p)
    span ℝ (((projectedLattice W).comap (G.subtype.restrictScalars ℤ)) : Set G) = ⊤ := by
  let G := graphSpace b (graphMatrix a d Q p)
  have := section_discrete (projectedLattice W) G
  have hn : 0 < p.1.val := (Finset.mem_Icc.mp p.1.property).1
  have : NeZero p.1.val := ⟨hn.ne'⟩
  obtain ⟨B,hB,N,hN⟩ := graphRational_integral_basis p.2.1 (graphTranslation a d p.2.2)
  have : IsZLattice ℝ ((projectedLattice W).comap (G.subtype.restrictScalars ℤ)) :=
    graphSpace_isZLattice b (graphMatrix a d Q p) (projectedLattice W) hb B N
      (by rw [hB]; positivity) hN
  exact IsZLattice.span_top

include hb in
theorem graphLift_injective :
    Function.Injective (graphLift (a := a) (d := d) (Q := Q) W b) := by
  intro p r h
  have hu := congrArg euclideanSpan h
  unfold graphLift at hu
  rw [euclideanSpan_rationalProjectionLift _ _ (graphLift_full W b hb p),
      euclideanSpan_rationalProjectionLift _ _ (graphLift_full W b hb r)] at hu
  exact graphMatrix_injective a d Q (graphSpace_injective b
    (projectionLift_injective _ hu))

include hb in
theorem graphLift_finrank :
    finrank ℚ (graphLift W b p) = finrank ℚ W + (k+1) := by
  rw [graphLift, rationalProjectionLift_finrank _ _ (graphLift_full W b hb p), graphSpace_finrank]

def graphFactor (l k : ℕ) (R : ℝ) :=
  (R + (l+1 : ℝ) * (R * (R+1)))^(k+1)

include hb in
theorem graphLift_height {R : ℝ} (ha : ∀ i, 0 < a i) (hd : ∀ j, 0 < d j)
    (hR : 0 ≤ R) (hu : ∀ i, ‖b (.inl i)‖ ≤ R * a i)
    (hv : ∀ j, ‖b (.inr j)‖ ≤ R * d j) (hc : ∀ i j, a i ≤ R * d j) :
    rationalHeight (graphLift W b p) ≤
      (rationalHeight W * graphFactor l k R * (∏ j, d j)) * (p.1.val : ℝ) := by
  rw [graphLift, rationalProjectionLift_height _ _ (graphLift_full W b hb p)]
  refine (mul_le_mul_of_nonneg_left (graphMatrix_covolume ha hd p b hR hu hv hc _ hb)
    (rationalHeight_pos W).le).trans_eq ?_
  unfold graphFactor
  ring

end
end Matrices
