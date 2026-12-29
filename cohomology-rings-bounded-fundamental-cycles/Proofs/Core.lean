module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

open Set
namespace ProductRigidity

section

variable {K V ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V]

/-- Simultaneous orbit equivalence. The maps A may be the graded projections.
The distinguished subspace ker p is optional (take p zero). -/
def Orbit (e : V) (A : ι → V →L[K] V) (p : V →L[K] V) (μ : V →L[K] V →L[K] V)
    (d : V →L[K] V) (ν : V →L[K] V →L[K] V) (δ : V →L[K] V) : Prop :=
  ∃ g : V ≃L[K] V, g e = e ∧ (∀ i x, g (A i x) = A i (g x)) ∧
    (∀ x, p (g x) = 0 ↔ p x = 0) ∧ (∀ x y, g (μ x y) = ν (g x) (g y)) ∧
    (∀ x, g (d x) = δ (g x))

variable [NormedSpace ℝ V] [IsScalarTower ℝ K V] [CompleteSpace V]


theorem realContinuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := inferInstance

local instance scalarContinuity : ContinuousSMul ℝ (V →L[K] V →L[K] V) :=
  realContinuous (E := V →L[K] V →L[K] V)

end

attribute [local instance] scalarContinuity

section

variable {K V B X ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V] [NormedSpace ℝ V] [IsScalarTower ℝ K V]
  [NormedAddCommGroup B] [NormedSpace K B] [NormedSpace ℝ B] [IsScalarTower ℝ K B]

/-- Endpoints of an arc parametrised smoothly enough for the rigidity proof.
Only the map into the ambient algebra must have a continuous derivative. -/
def Arc (μ : X → V →L[K] V →L[K] V) (f : X → V →L[K] B)
    (w : X → B →L[K] K) (x y : X) : Prop :=
  ∃ (γ : ℝ → X) (dμ : ℝ → V →L[K] V →L[K] V) (df : ℝ → V →L[K] B),
    γ 0 = x ∧ γ 1 = y ∧
    (∀ t, HasDerivAt (μ ∘ γ) (dμ t) t) ∧ (∀ t, HasDerivAt (f ∘ γ) (df t) t) ∧
    Continuous df ∧ Continuous (w ∘ γ)

end

end ProductRigidity
