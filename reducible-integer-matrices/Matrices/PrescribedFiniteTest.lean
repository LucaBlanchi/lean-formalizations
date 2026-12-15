module

public import Matrices.PrescribedFiniteOrbit
public import Matrices.AdelicAdditivePrincipal

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module LocalOrder MeasureTheory
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a k N : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K) (P : PowerOrder (𝓞 K) k)
    {B : Matrix (Fin n) (Fin n) ℚ}

private theorem scalar_apply (r : FinRing K) (x : Fin a → FinRing K) :
    Matrix.scalar (Fin a) r *ᵥ x = r • x := by
  rw [Matrix.scalar_apply]
  funext i
  rw [Matrix.mulVec_diagonal]
  rfl

theorem finite_transport
    (hb : ∀ x,rationalCoords e (B *ᵥ x) = algebraMap (𝓞 K) K P.θ • rationalCoords e x) :
    (finiteCoords e).matrix (Matrix.scalar (Fin a) (diagInt K P.θ)) =
      B.map (algebraMap ℚ (FinRing ℚ)) := by
  let φ := algebraMap ℚ (FinRing ℚ)
  let ψ := algebraMap K (FinRing K)
  have he (x : Fin n → ℚ) :
      (finiteCoords e).matrix (Matrix.scalar (Fin a) (diagInt K P.θ)) *ᵥ (fun i => φ (x i)) =
        fun i => φ ((B *ᵥ x) i) := by
    apply (finiteCoords e).u.injective
    rw [FinCoords.matrix_apply,finiteCoords_diagonal,finiteCoords_diagonal,hb,
      scalar_apply]
    exact funext fun _ => (map_mul ψ _ _).symm
  ext i j : 1
  have hh := congrFun (he (Pi.single j 1)) i
  have hx : (fun k : Fin n => φ ((Pi.single j (1 : ℚ) : Fin n → ℚ) k)) =
      Pi.single j (1 : FinRing ℚ) := by
    funext k
    by_cases h : k = j <;> simp [h]
  rw [hx,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
  exact hh

def FiniteTest (B : Matrix (Fin n) (Fin n) ℚ) (g : FiniteAdelicGL ℚ n) :=
  g.val * B.map (algebraMap ℚ (FinRing ℚ)) * g.inv ∈ (integralMatrixMap ℚ n).range

theorem finite_stable
    (hb : ∀ x,rationalCoords e (B *ᵥ x) = algebraMap (𝓞 K) K P.θ • rationalCoords e x)
    (g : FiniteAdelicGL ℚ n) (h : FiniteTest B g) : (finiteCoords e).stable g P := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := ((finiteCoords e).mem_lattice g).mp hx
  have hh := (integralMatrix_iff _).mp h _ hz
  change integralVec (g.val *ᵥ (finiteCoords e).u.symm _)
  rw [← scalar_apply,← FinCoords.matrix_apply,
    AddEquiv.symm_apply_apply,finite_transport e P hb,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact hh

end
end Matrices.Prescribed
