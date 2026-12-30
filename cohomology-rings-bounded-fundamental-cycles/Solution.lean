module

public import Proofs

@[expose] public section

open Set
namespace ProductRigidity

attribute [local instance] scalarContinuity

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
  exact transport hc he ha hp dm dq hm hq a b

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
  exact graded_orbit he hm ha hv hb hd hs ht hc hp path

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
  exact components he hm ha hv hb hd hs ht hc hp hf harc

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
  exact derivation_exact cv c hc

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
  exact continuous_lift hl hr hy hc hex hz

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
  exact differential_orbit cv c hc dd df hf hr hL hR hy δy ky he hT hp hm a b

end

end ProductRigidity

namespace ProductRigidity.Torus
open Matrix Polynomial Function
open scoped Classical
noncomputable section

theorem characteristic (u v : ℤ) :
    (monodromy u v).charpoly = (X^2 - 3*X + 1)^2 ∧
    IsUnit (monodromy u v) ∧ IsUnit (monodromy u v - 1) := by
  exact characteristic_proof u v

theorem split (k : ℕ) :
    let u := (coeff k).1
    let v := (coeff k).2
    ∃ P Q : Six ≃ₗ[ℤ] Six,
      (∀ z, difference u v (P z) = Q (truncate z)) ∧
      ∀ t d t' d', pairing (P (tailPair t d)) (P (tailPair t' d')) =
        10*11^k*t*t' := by
  exact split_proof k

theorem values_eq (k : ℕ) : values k = {n | 10 * 11^k ∣ n} := by
  exact values_eq_proof k

theorem distinct : Injective values := by
  exact distinct_proof

end
end ProductRigidity.Torus
