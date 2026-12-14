module

public import AiMath.QuantumQueryNormalizedProjection
public import AiMath.QuantumQueryAncillaInstrument
public import AiMath.QuantumQueryInstrumentReindex
public import AiMath.QuantumQueryRealPOVM
public import AiMath.QuantumQueryTargets

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

noncomputable def projectionColumnState (n q : ℕ) (x y : Cube n) : ℝ :=
  cutoffKernel n q y x / Real.sqrt ((cutoff n q).card / (2:ℝ)^n)

/-- Any valid real two-outcome measurement on the normalized projection columns
is an actual q-bit-query algorithm, with exactly those Born errors. This is
the bridge from the finite measurement calculation to the physical optimal
error, not an assumed query-state representation. -/
theorem projection_measurement_feasible (n q : ℕ) (f : Cube n → Bool)
    (E : Matrix (Cube n) (Cube n) ℝ) (hE : E.PosSemidef) (hE' : (1-E).PosSemidef)
    (e : ℝ) (he : 0 ≤ e)
    (herr : ∀ x, (if f x then
      projectionColumnState n q x ⬝ᵥ ((1-E) *ᵥ projectionColumnState n q x) else
      projectionColumnState n q x ⬝ᵥ (E *ᵥ projectionColumnState n q x)) ≤ e) :
    e ∈ quantumFeasibleErrors n q f := by
  obtain ⟨G,hG⟩ := binaryInstrument_of_real_povm_probabilities E hE hE'
  let Ga := G.reindex (decodedSubsetLabel n)
  let Gp : BinaryInstrument (QueryWorkspace n (Fintype.card (Finset (Fin n)))) := Ga.ancillaLift
  let ψ : Cube n → QueryWorkspace n (Fintype.card (Finset (Fin n))) → ℂ :=
    fun x => phaseLift (n := n) (normalizedProjectionAncilla n q x)
  have hψ : PhysicalBitCircuit n (Fintype.card (Finset (Fin n))) q ψ :=
    normalizedProjectionAncilla_physical n q
  have hp (W : Matrix (Cube n) (Cube n) ℂ) (x : Cube n) :
      acceptance (ancillaMatrix (n := n) (W.submatrix (decodedSubsetLabel n) (decodedSubsetLabel n))) ψ x =
        ∑ y,Complex.normSq ((W *ᵥ (fun z => (projectionColumnState n q x z : ℂ))) y) := by
    rw [ancillaLift_acceptance]
    exact reindex_measurement_mass W (decodedSubsetLabel n)
      (fun z => (projectionColumnState n q x z : ℂ))
  refine ⟨he,Fintype.card (Finset (Fin n)),q,Fintype.card_pos,Nat.le_refl q,ψ,hψ,Gp,?_⟩
  intro x
  have hx := herr x
  cases hf : f x with
  | false =>
    simp only [hf,Bool.false_eq_true,ite_false] at hx ⊢
    change acceptance (ancillaMatrix (n := n) (G.one.submatrix (decodedSubsetLabel n) (decodedSubsetLabel n))) ψ x ≤ e
    rw [hp,(hG (projectionColumnState n q x)).1]
    exact hx
  | true =>
    simp only [hf,ite_true] at hx ⊢
    change acceptance (ancillaMatrix (n := n) (G.zero.submatrix (decodedSubsetLabel n) (decodedSubsetLabel n))) ψ x ≤ e
    rw [hp,(hG (projectionColumnState n q x)).2]
    exact hx

 theorem quantumError_le_projection_measurement (n q : ℕ) (f : Cube n → Bool)
    (E : Matrix (Cube n) (Cube n) ℝ) (hE : E.PosSemidef) (hE' : (1-E).PosSemidef)
    (e : ℝ) (he : 0 ≤ e)
    (herr : ∀ x, (if f x then
      projectionColumnState n q x ⬝ᵥ ((1-E) *ᵥ projectionColumnState n q x) else
      projectionColumnState n q x ⬝ᵥ (E *ᵥ projectionColumnState n q x)) ≤ e) :
    quantumError n q f ≤ e :=
  csInf_le (quantumFeasibleErrors_bddBelow n q f)
    (projection_measurement_feasible n q f E hE hE' e he herr)

#print axioms quantumError_le_projection_measurement
end AiMath.Quantum
