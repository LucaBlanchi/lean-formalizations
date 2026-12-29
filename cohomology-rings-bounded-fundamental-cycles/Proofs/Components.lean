module

public import Proofs.Grading
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

namespace ProductRigidity

attribute [local instance] scalarContinuity

variable {K V B X ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V] [NormedSpace ℝ V] [IsScalarTower ℝ K V]
  [NormedAddCommGroup B] [NormedSpace K B] [NormedSpace ℝ B] [IsScalarTower ℝ K B]

variable {m : B →L[K] B →L[K] B} {e : V} {u : B}
  {A : ι → V →L[K] V} {D : ι → B →L[K] B}
  {μ : X → V →L[K] V →L[K] V} {f : X → V →L[K] B} {w : X → B →L[K] K}
  [Fintype ι] {σ : ι → ι} {sign : ι → ι → K}
  [FiniteDimensional K V]

theorem graded_orbit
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
  let : CompleteSpace V := FiniteDimensional.complete K V
  induction path with
  | refl => exact Orbit.refl
  | @tail a b _ hab ih =>
    refine ih.trans ?_
    obtain ⟨γ, dμ, df, h0, h1, dm, dF, cf, cw⟩ := hab
    rw [← h0, ← h1]
    refine path_orbit dF cf cw dm (D := D) (fun s => he (γ s)) (fun s => hm (γ s)) ha
      (fun s => twisted_trace hv hb (hd (γ s)) hs (ht (γ s)) hc)
      (fun s => nondegenerate hv hb (hd (γ s)) hs (ht (γ s)) (hp (γ s)))
      (fun s => hd (γ s)) ?_ 0 1
    intro s i z
    refine ⟨A (σ i) z, fun b => ?_⟩
    simpa only [Function.comp_apply, hd] using adjoint hs.injective hb (ht (γ s)) i (f (γ s) z) b

open Set

theorem closed_saturated [TopologicalSpace X] (hf : (range (connectedComponent (α := X))).Finite)
    {S : Set X} (hs : ∀ x ∈ S, connectedComponent x ⊆ S) : IsClosed S := by
  let J := connectedComponent '' S
  have hj : J.Finite := hf.subset (image_subset_range _ _)
  have he : S = ⋃ c ∈ J, c := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponent⟩,
      by rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩; exact hs y hy hx⟩
  rw [he]
  exact hj.isClosed_biUnion (by rintro _ ⟨_, _, rfl⟩; exact isClosed_connectedComponent)

theorem finite_orbits [TopologicalSpace X] (hf : (range (connectedComponent (α := X))).Finite)
    {R : X → X → Prop} (symm : ∀ x y, R x y → R y x)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (hr : ∀ x y, y ∈ connectedComponent x → R x y) :
    (range (fun x => {y | R x y})).Finite ∧ ∀ x, IsClopen {y | R x y} := by
  constructor
  · let J := range (connectedComponent (α := X))
    have hj : Finite J := hf
    have H : ∀ c : J, ∃ x, connectedComponent x = c.val := fun c => c.property
    choose rep hrep using H
    refine (finite_range (fun c => {y | R (rep c) y})).subset ?_
    rintro _ ⟨x, rfl⟩
    let j : J := ⟨connectedComponent x, mem_range_self _⟩
    refine ⟨j, ?_⟩
    have h := hr (rep j) x (by rw [hrep]; exact mem_connectedComponent)
    ext y
    exact ⟨trans _ _ _ (symm _ _ h), trans _ _ _ h⟩
  · intro x
    exact ⟨closed_saturated hf (fun y hy z hz => trans _ _ _ hy (hr y z hz)),
      isClosed_compl_iff.mp (closed_saturated hf
        (fun y hy z hz h => hy (trans _ _ _ h (symm _ _ (hr y z hz)))))⟩


/-- The Euclidean assertion of the orbit lemma, conditional only on the explicit
graded setup and the two component facts supplied by semialgebraic geometry. -/
theorem components [TopologicalSpace X]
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
      ∀ x, IsClopen {y | Orbit e A 0 (μ x) 0 (μ y) 0} :=
  finite_orbits (R := fun x y => Orbit e A 0 (μ x) 0 (μ y) 0) hf
    (fun _ _ => Orbit.symm) (fun _ _ _ => Orbit.trans)
    (fun x y h => graded_orbit he hm ha hv hb hd hs ht hc hp (harc x y h))

end ProductRigidity
