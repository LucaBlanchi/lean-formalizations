module

public import Proofs.Lift
public import Proofs.Derivation

@[expose] public section

set_option maxHeartbeats 1500000

namespace ProductRigidity

attribute [local instance] scalarContinuity

variable {K E F G V W Y ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V] [NormedSpace ℝ V] [IsScalarTower ℝ K V]
  [NormedAddCommGroup W] [NormedSpace K W]
  [NormedAddCommGroup Y] [NormedSpace K Y] [NormedSpace ℝ Y] [IsScalarTower ℝ K Y]
  {d d' : ℝ → V →L[K] V} {f f' : ℝ → V →L[K] Y}
  {D : Y →L[K] Y}

theorem variation (dd : ∀ t, HasDerivAt d (d' t) t) (df : ∀ t, HasDerivAt f (f' t) t)
    (hs : ∀ t x, d t (d t x) = 0) (hf : ∀ t x, D (f t x) = f t (d t x))
    (t : ℝ) (x : V) :
    d t (d' t x) + d' t (d t x) = 0 ∧ D (f' t x) - f' t (d t x) = f t (d' t x) := by
  have H := evalD (dd t) (evalConstD (dd t) x)
  rw [show (fun s => d s (d s x)) = (fun _ => 0) from funext fun s => hs s x] at H
  have M := constEvalD D (evalConstD (df t) x)
  rw [show (fun s => D (f s x)) = (fun s => f s (d s x)) from funext fun s => hf s x] at M
  refine ⟨(add_comm _ _).trans (H.unique (hasDerivAt_const t _)), ?_⟩
  rw [M.unique (evalD (df t) (evalConstD (dd t) x)), add_sub_cancel_left]

variable [NormedAddCommGroup E] [InnerProductSpace K E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace K F] [CompleteSpace F] [FiniteDimensional K F]
  [NormedAddCommGroup G] [InnerProductSpace K G] [CompleteSpace G]
  {n : ℕ} {v : Fin n → V} {H : E →L[K] V →L[K] V} {l : E →L[K] V →L[K] W}
  {Δ : F →L[K] V →L[K] V} {k : F →L[K] V →L[K] W}
  {A U : Fin n → Submodule K V} {B J : Fin n → Submodule K W}
  {q : ℝ → W →L[K] W} {r : ℝ → Y →L[K] W}
  {L : ℝ → E →L[K] F} {R : ℝ → F →L[K] G} {y : ℝ → F}
  {e : V} {T : ι → V →L[K] V} {p : V →L[K] V} {m : V →L[K] V →L[K] V}

/-- Differential rigidity in finite generator coordinates. The two
Hilbert-space matrices are the differential in the derivation complex
and its successor. We derive both exactness and continuous solvability. -/
theorem differential_orbit [CompleteSpace V]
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
  have hz : ∀ t, R t (y t) = 0 := by
    intro t
    apply ((c t).zero _).mpr
    intro x
    obtain ⟨h1, h2⟩ := variation dd df (fun s => (c s).sq) hf t x
    simp only [δy, ky, ContinuousLinearMap.comp_apply, hr, ← map_sub, h2, h1, and_self]
  obtain ⟨z, cz, hz'⟩ := continuous_lift hL hR hy
    (fun t => (c t).square) (fun t => derivation_exact cv (c t) (hc t)) hz
  refine transport (m := fun _ => m) (m' := fun _ => 0) (H.continuous.comp cz)
    (fun t => he (z t)) (fun t => hT (z t)) (fun t => hp (z t)) (fun t => hasDerivAt_const t m)
    dd ?_ ?_ a b
  · intro t x u
    simp [hm]
  · intro t x
    have h := (c t).lower (z t) x
    rw [hz', δy] at h
    exact h

end ProductRigidity
