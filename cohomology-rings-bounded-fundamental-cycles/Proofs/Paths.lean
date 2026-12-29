module

public import Proofs.Transport
public import Proofs.Retraction

@[expose] public section

set_option maxHeartbeats 1500000

namespace ProductRigidity

attribute [local instance] scalarContinuity

variable {K V B ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V] [NormedSpace ℝ V] [IsScalarTower ℝ K V]
  [NormedAddCommGroup B] [NormedSpace K B] [NormedSpace ℝ B] [IsScalarTower ℝ K B]
  {m : B →L[K] B →L[K] B} {e : V} {u : B}
  {A : ι → V →L[K] V} {D : ι → B →L[K] B}
  {μ μ' : ℝ → V →L[K] V →L[K] V} {f f' : ℝ → V →L[K] B} {w : ℝ → B →L[K] K}

theorem infinitesimal (t : ℝ)
    (df : HasDerivAt f (f' t) t) (dm : HasDerivAt μ (μ' t) t)
    (hm : ∀ s x y, f s (μ s x y) = m (f s x) (f s y))
    (ha : ∀ a b c, m (m a b) c = m a (m b c))
    (ht : ∀ y, ∃ z, ∀ b, w t (m b (f t y)) = w t (m (f t z) b))
    (hp : ((test m (f t) (w t)).comp (f t)).IsInvertible) :
    let h := (retract m (f t) (w t)).comp (f' t)
    ∀ x y, μ' t x y = μ t (h x) y + μ t x (h y) - h (μ t x y) := by
  intro h x y
  have H := evalD df (evalConstD (evalConstD dm x) y)
  have J := evalD (constEvalD m (evalConstD df x)) (evalConstD df y)
  have M : (fun s => f s (μ s x y)) = (fun s => m (f s x) (f s y)) :=
    funext fun s => hm s x y
  rw [M] at H
  have L := congrArg (retract m (f t) (w t)) (H.unique J)
  rw [map_add, map_add, retract_left hp, retract_mul_left hp (hm t) ha,
      retract_mul_right hp (hm t) ha ht] at L
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans L)

/-- Rigidity along smooth paths of products embedded in one fixed algebra.
No variation formula or smooth choice of retraction is assumed. -/
theorem path_orbit [CompleteSpace V]
    (df : ∀ t, HasDerivAt f (f' t) t) (cf : Continuous f') (cw : Continuous w)
    (dm : ∀ t, HasDerivAt μ (μ' t) t)
    (he : ∀ s, f s e = u)
    (hm : ∀ s x y, f s (μ s x y) = m (f s x) (f s y))
    (ha : ∀ a b c, m (m a b) c = m a (m b c))
    (ht : ∀ t y, ∃ z, ∀ b, w t (m b (f t y)) = w t (m (f t z) b))
    (hp : ∀ t, ((test m (f t) (w t)).comp (f t)).IsInvertible)
    (hd : ∀ s i x, D i (f s x) = f s (A i x))
    (hadj : ∀ t i x, ∃ z, ∀ b, w t (m (f t x) (D i b)) = w t (m (f t z) b))
    (a b : ℝ) : Orbit e A 0 (μ a) 0 (μ b) 0 := by
  let r := fun t => retract m (f t) (w t)
  have cr : Continuous r := continuous_retract
    (continuous_iff_continuousAt.mpr fun t => (df t).continuousAt) cw hp
  have ch := cr.clm_comp cf
  refine transport (q := fun _ => 0) (q' := fun _ => 0) ch ?_ ?_ (by simp) dm
    (fun s => hasDerivAt_const s _) (fun t => infinitesimal t (df t) (dm t) hm ha (ht t) (hp t))
    (by simp) a b
  · intro t
    have H := evalConstD (df t) e
    rw [show (fun s => f s e) = (fun _ => u) from funext he] at H
    simp [H.unique (hasDerivAt_const t u)]
  · intro t i x
    have H := constEvalD (D i) (evalConstD (df t) x)
    rw [show (fun s => D i (f s x)) = (fun s => f s (A i x)) from
      funext fun s => hd s i x] at H
    rw [ContinuousLinearMap.comp_apply, ← H.unique (evalConstD (df t) (A i x))]
    exact retract_intertwine (hp t) (hd t i) (hadj t i) _

end ProductRigidity
