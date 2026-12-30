module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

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

section

variable {K E F G V W : Type*} [RCLike K]
  [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F]
  [NormedAddCommGroup G] [NormedSpace K G]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup W] [NormedSpace K W]

/-- At one generator v, A contains possible values of δv and B those of kv.
U and J contain the values allowed for hv and lv. For a distinguished closed
generator one can use A = 0 and restrict U to the chosen representatives. -/
def Compatible (d : V →L[K] V) (q : W →L[K] W) (P : V →L[K] W)
    (A : Submodule K V) (B : Submodule K W) (U : Submodule K V) (J : Submodule K W) : Prop :=
  (∀ u ∈ U, P u ∈ B ∧ q (P u) = P (d u)) ∧
  (∀ a ∈ A, d a = 0 → (∃ b ∈ B, q b = P a) → ∃ u ∈ U, d u = a) ∧
  (∀ b ∈ B, q b = 0 → ∃ v ∈ U, d v = 0 ∧ ∃ w ∈ J, b - P v = q w)

end

section

variable {K E F G V W : Type*} [RCLike K]
  [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F]
  [NormedAddCommGroup G] [NormedSpace K G]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup W] [NormedSpace K W]
  {n : ℕ}

/-- The coordinates of the two derivation spaces. H and l encode degree
0 and -1 derivations, Δ and k encode degree 1 and 0 derivations. The
restriction to a generator recovers its value in the algebra or its dual. -/
structure Coordinates (v : Fin n → V)
    (H : E →L[K] V →L[K] V) (l : E →L[K] V →L[K] W)
    (Δ : F →L[K] V →L[K] V) (k : F →L[K] V →L[K] W)
    (A U : Fin n → Submodule K V) (B J : Fin n → Submodule K W) : Prop where
  detect : ∀ y, (∀ i, Δ y (v i) = 0 ∧ k y (v i) = 0) → y = 0
  degrees : ∀ y i, Δ y (v i) ∈ A i ∧ k y (v i) ∈ B i
  extend : ∀ i, ∀ u ∈ U i, ∀ w ∈ J i, ∃ x,
    (∀ j : Fin n, j.val < i.val → H x (v j) = 0 ∧ l x (v j) = 0) ∧ H x (v i) = u ∧ l x (v i) = w

/-- Graded commutators and the dual-module equation. The last two conditions
express that each dv uses only earlier generators, on evaluation by derivations. -/
structure ComplexData (v : Fin n → V)
    (H : E →L[K] V →L[K] V) (l : E →L[K] V →L[K] W)
    (Δ : F →L[K] V →L[K] V) (k : F →L[K] V →L[K] W)
    (d : V →L[K] V) (q : W →L[K] W) (P : V →L[K] W)
    (L : E →L[K] F) (R : F →L[K] G) : Prop where
  sq : ∀ x, d (d x) = 0
  dual_sq : ∀ y, q (q y) = 0
  chain : ∀ x, q (P x) = P (d x)
  lower : ∀ x a, Δ (L x) a = d (H x a) - H x (d a)
  upper : ∀ x a, k (L x) a = P (H x a) + q (l x a) + l x (d a)
  zero : ∀ z, R z = 0 ↔ ∀ a,
    d (Δ z a) + Δ z (d a) = 0 ∧ q (k z a) - k z (d a) = P (Δ z a)
  H_lower : ∀ (i : Fin n) x, (∀ j : Fin n, j.val < i.val → H x (v j) = 0 ∧ l x (v j) = 0) →
    H x (d (v i)) = 0 ∧ l x (d (v i)) = 0
  Δ_lower : ∀ (i : Fin n) y, (∀ j : Fin n, j.val < i.val → Δ y (v j) = 0 ∧ k y (v j) = 0) →
    Δ y (d (v i)) = 0 ∧ k y (d (v i)) = 0

end

section

variable {K V ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V]
variable {e : V} {A : ι → V →L[K] V} {p : V →L[K] V}
variable [NormedSpace ℝ V] [IsScalarTower ℝ K V] [CompleteSpace V]

/-- Integrating a continuous infinitesimal change of basis preserves the product, differential, unit, grading and distinguished subspace. -/
theorem inner_variations {m m' : ℝ → V →L[K] V →L[K] V} {q q' h : ℝ → V →L[K] V}
    (hc : Continuous h) (he : ∀ t, h t e = 0)
    (ha : ∀ t i x, h t (A i x) = A i (h t x))
    (hp : ∀ t x, p (h t x) = p (h t (p x)))
    (dm : ∀ t, HasDerivAt m (m' t) t) (dq : ∀ t, HasDerivAt q (q' t) t)
    (hm : ∀ t x y, m' t x y = m t (h t x) y + m t x (h t y) - h t (m t x y))
    (hq : ∀ t x, q' t x = q t (h t x) - h t (q t x)) (a b : ℝ) :
    Orbit e A p (m a) (q a) (m b) (q b) := by
  sorry

end

section

variable {K V B X ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V] [NormedSpace ℝ V] [IsScalarTower ℝ K V]
  [NormedAddCommGroup B] [NormedSpace K B] [NormedSpace ℝ B] [IsScalarTower ℝ K B]
variable {m : B →L[K] B →L[K] B} {e : V} {u : B}
  {A : ι → V →L[K] V} {D : ι → B →L[K] B}
  {μ : X → V →L[K] V →L[K] V} {f : X → V →L[K] B} {w : X → B →L[K] K}
  [Fintype ι] {σ : ι → ι} {sign : ι → ι → K}
  [FiniteDimensional K V]


/-- Graded products related by a finite chain of arcs of triples lie in the same orbit. -/
theorem piecewise_orbit
    (he : ∀ s, f s e = u)
    (hm : ∀ s x y, f s (μ s x y) = m (f s x) (f s y))
    (ha : ∀ a b c, m (m a b) c = m a (m b c))
    (hv : ∀ x, ∑ i, A i x = x) (hb : ∀ b, ∑ i, D i b = b)
    (hd : ∀ s i x, D i (f s x) = f s (A i x))
    (hs : Function.Involutive σ)
    (ht : ∀ s i j, i ≠ σ j → ∀ x y, w s (m (D i x) (D j y)) = 0)
    (hc : ∀ i j x y, m (D i x) (D j y) = sign i j • m (D j y) (D i x))
    (hp : ∀ s i x, (∀ y, w s (m (f s (A (σ i) y)) (f s (A i x))) = 0) → A i x = 0)
    {x y : X} (path : Relation.ReflTransGen (Arc μ f w) x y) :
    Orbit e A 0 (μ x) 0 (μ y) 0 := by
  sorry

end

section

variable {K V B X ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V] [NormedSpace ℝ V] [IsScalarTower ℝ K V]
  [NormedAddCommGroup B] [NormedSpace K B] [NormedSpace ℝ B] [IsScalarTower ℝ K B]
variable {m : B →L[K] B →L[K] B} {e : V} {u : B}
  {A : ι → V →L[K] V} {D : ι → B →L[K] B}
  {μ : X → V →L[K] V →L[K] V} {f : X → V →L[K] B} {w : X → B →L[K] K}
  [Fintype ι] {σ : ι → ι} {sign : ι → ι → K}
  [FiniteDimensional K V]


/-- Finitely many clopen orbit loci, given the component and arc data. -/
theorem component_orbits [TopologicalSpace X]
    (he : ∀ s, f s e = u)
    (hm : ∀ s x y, f s (μ s x y) = m (f s x) (f s y))
    (ha : ∀ a b c, m (m a b) c = m a (m b c))
    (hv : ∀ x, ∑ i, A i x = x) (hb : ∀ b, ∑ i, D i b = b)
    (hd : ∀ s i x, D i (f s x) = f s (A i x))
    (hs : Function.Involutive σ)
    (ht : ∀ s i j, i ≠ σ j → ∀ x y, w s (m (D i x) (D j y)) = 0)
    (hc : ∀ i j x y, m (D i x) (D j y) = sign i j • m (D j y) (D i x))
    (hp : ∀ s i x, (∀ y, w s (m (f s (A (σ i) y)) (f s (A i x))) = 0) → A i x = 0)
    (hf : (range (connectedComponent (α := X))).Finite)
    (harc : ∀ x y, y ∈ connectedComponent x → Relation.ReflTransGen (Arc μ f w) x y) :
    (range (fun x => {y | Orbit e A 0 (μ x) 0 (μ y) 0})).Finite ∧
      ∀ x, IsClopen {y | Orbit e A 0 (μ x) 0 (μ y) 0} := by
  sorry

end

section

variable {K E F G V W : Type*} [RCLike K]
  [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F]
  [NormedAddCommGroup G] [NormedSpace K G]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup W] [NormedSpace K W]
  {n : ℕ}
variable {v : Fin n → V} {H : E →L[K] V →L[K] V} {l : E →L[K] V →L[K] W}
    {Δ : F →L[K] V →L[K] V} {k : F →L[K] V →L[K] W}
    {A U : Fin n → Submodule K V} {B J : Fin n → Submodule K W}
    {d : V →L[K] V} {q : W →L[K] W} {P : V →L[K] W}
    {L : E →L[K] F} {R : F →L[K] G}


/-- A closed pair of derivations admits a primitive in generator coordinates. -/
theorem generator_lift (cv : Coordinates v H l Δ k A U B J)
    (c : ComplexData v H l Δ k d q P L R)
    (hc : ∀ i, Compatible d q P (A i) (B i) (U i) (J i)) :
    ∀ y, R y = 0 → ∃ x, L x = y := by
  sorry

end

section

variable {K E F G : Type*} [RCLike K]
  [NormedAddCommGroup E] [InnerProductSpace K E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace K F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace K G] [CompleteSpace G]


/-- Continuous primitives in an exact family of three-term complexes. -/
theorem continuous_primitives [FiniteDimensional K F]
    {L : ℝ → E →L[K] F} {R : ℝ → F →L[K] G} {y : ℝ → F}
    (hl : Continuous L) (hr : Continuous R) (hy : Continuous y)
    (hc : ∀ t x, R t (L t x) = 0)
    (hex : ∀ t z, R t z = 0 → ∃ x, L t x = z)
    (hz : ∀ t, R t (y t) = 0) :
    ∃ x : ℝ → E, Continuous x ∧ ∀ t, L t (x t) = y t := by
  sorry

end

section

variable {K E F G V W Y ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V] [NormedSpace ℝ V] [IsScalarTower ℝ K V]
  [NormedAddCommGroup W] [NormedSpace K W]
  [NormedAddCommGroup Y] [NormedSpace K Y] [NormedSpace ℝ Y] [IsScalarTower ℝ K Y]
  {d d' : ℝ → V →L[K] V} {f f' : ℝ → V →L[K] Y}
  {D : Y →L[K] Y}

variable [NormedAddCommGroup E] [InnerProductSpace K E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace K F] [CompleteSpace F] [FiniteDimensional K F]
  [NormedAddCommGroup G] [InnerProductSpace K G] [CompleteSpace G]
  {n : ℕ} {v : Fin n → V} {H : E →L[K] V →L[K] V} {l : E →L[K] V →L[K] W}
  {Δ : F →L[K] V →L[K] V} {k : F →L[K] V →L[K] W}
  {A U : Fin n → Submodule K V} {B J : Fin n → Submodule K W}
  {q : ℝ → W →L[K] W} {r : ℝ → Y →L[K] W}
  {L : ℝ → E →L[K] F} {R : ℝ → F →L[K] G} {y : ℝ → F}
  {e : V} {T : ι → V →L[K] V} {p : V →L[K] V} {m : V →L[K] V →L[K] V}

/-- Differentials in one smooth family are conjugate under the stated generator and cohomological conditions. -/
theorem rigid_differential [CompleteSpace V]
    (cv : Coordinates v H l Δ k A U B J)
    (c : ∀ t, ComplexData v H l Δ k (d t) (q t) ((r t).comp (f t)) (L t) (R t))
    (hc : ∀ t i, Compatible (d t) (q t) ((r t).comp (f t)) (A i) (B i) (U i) (J i))
    (dd : ∀ t, HasDerivAt d (d' t) t) (df : ∀ t, HasDerivAt f (f' t) t)
    (hf : ∀ t x, D (f t x) = f t (d t x)) (hr : ∀ t b, q t (r t b) = r t (D b))
    (hL : Continuous L) (hR : Continuous R) (hy : Continuous y)
    (δy : ∀ t, Δ (y t) = d' t) (ky : ∀ t, k (y t) = (r t).comp (f' t))
    (he : ∀ z, H z e = 0) (hT : ∀ z i x, H z (T i x) = T i (H z x))
    (hp : ∀ z x, p (H z x) = p (H z (p x)))
    (hm : ∀ z x u, H z (m x u) = m (H z x) u + m x (H z u))
    (a b : ℝ) : Orbit e T p m (d a) m (d b) := by
  sorry

end

end ProductRigidity

namespace ProductRigidity.Torus
open Matrix Polynomial Function
open scoped Classical
noncomputable section

/-- Multiplication by 3 + φ on ℤ[φ]. -/
def coeff : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k+1 => let (u,v) := coeff k; (3*u+v, u+4*v)

abbrev Four := Fin 4 → ℤ
abbrev Six := Fin 6 → ℤ

/-- Columns of the automorphism, in the two copies of the basis (1,φ). -/
def columns (u v : ℤ) : Fin 4 → Four :=
  ![![1,1,0,0], ![1,2,0,0], ![u,v,1,1], ![v,u+v,1,2]]

/-- Order 12,13,14,23,24,34. -/
def pairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def alternating (x : Six) (p q : Four) : ℤ :=
  ∑ i : Fin 6, x i * (p (pairs i).1 * q (pairs i).2 - p (pairs i).2 * q (pairs i).1)

def difference (u v : ℤ) (x : Six) : Six :=
  fun i => alternating x (columns u v (pairs i).1) (columns u v (pairs i).2) - x i

def pairing (x y : Six) : ℤ :=
  x 0*y 5 - x 1*y 4 + x 2*y 3 + x 3*y 2 - x 4*y 1 + x 5*y 0

def monodromy (u v : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of (fun i j => columns u v j i)

def truncate (z : Six) : Six := ![z 0, z 1, z 2, z 3, 0, 0]

def tailPair (t d : ℤ) : Six := ![0,0,0,0,t,d]

def values (k : ℕ) : Set ℤ :=
  let u := (coeff k).1
  let v := (coeff k).2
  {n | ∃ x y : Six, difference u v x = 0 ∧ difference u v y = 0 ∧ pairing x y = n}

theorem characteristic (u v : ℤ) :
    (monodromy u v).charpoly = (X^2 - 3*X + 1)^2 ∧
    IsUnit (monodromy u v) ∧ IsUnit (monodromy u v - 1) := by
  sorry

theorem split (k : ℕ) :
    let u := (coeff k).1
    let v := (coeff k).2
    ∃ P Q : Six ≃ₗ[ℤ] Six,
      (∀ z, difference u v (P z) = Q (truncate z)) ∧
      ∀ t d t' d', pairing (P (tailPair t d)) (P (tailPair t' d')) =
        10*11^k*t*t' := by
  sorry

theorem values_eq (k : ℕ) : values k = {n | 10 * 11^k ∣ n} := by
  sorry

theorem distinct : Injective values := by
  sorry

end
end ProductRigidity.Torus
