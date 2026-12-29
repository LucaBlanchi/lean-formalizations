module

public import Proofs.Triangular
public import Proofs.Transport

@[expose] public section

namespace ProductRigidity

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

variable {v : Fin n → V} {H : E →L[K] V →L[K] V} {l : E →L[K] V →L[K] W}
    {Δ : F →L[K] V →L[K] V} {k : F →L[K] V →L[K] W}
    {A U : Fin n → Submodule K V} {B J : Fin n → Submodule K W}
    {d : V →L[K] V} {q : W →L[K] W} {P : V →L[K] W}
    {L : E →L[K] F} {R : F →L[K] G}

theorem ComplexData.square (c : ComplexData v H l Δ k d q P L R) (x : E) : R (L x) = 0 := by
  apply (c.zero _).mpr
  intro a
  simp only [c.lower, c.upper, map_sub, map_add, c.sq, c.dual_sq, c.chain, map_zero]
  constructor <;> abel

theorem derivation_exact (cv : Coordinates v H l Δ k A U B J)
    (c : ComplexData v H l Δ k d q P L R)
    (hc : ∀ i, Compatible d q P (A i) (B i) (U i) (J i)) :
    ∀ y, R y = 0 → ∃ x, L x = y := by
  let a := fun i => Δ.flip (v i)
  let b := fun i => k.flip (v i)
  refine triangular_exact c.square (a := a) (b := b) ⟨?_, hc, ?_, ?_⟩
  · intro y hy
    exact cv.detect y (fun i => hy i i.isLt)
  · intro i y hy h0
    obtain ⟨hd, hk⟩ := (c.zero y).mp hy (v i)
    obtain ⟨hz, hz'⟩ := c.Δ_lower i y h0
    rw [hz, add_zero] at hd
    rw [hz', sub_zero] at hk
    exact ⟨(cv.degrees y i).1, (cv.degrees y i).2, hd, hk⟩
  · intro i u hu w hw
    obtain ⟨x, h0, hx, hw'⟩ := cv.extend i u hu w hw
    refine ⟨x, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨h1, h2⟩ := c.H_lower j x (fun r hr => h0 r (lt_trans hr hj))
      change Δ (L x) (v j) = 0 ∧ k (L x) (v j) = 0
      rw [c.lower, c.upper, (h0 j hj).1, (h0 j hj).2, h1, h2]
      simp
    · change Δ (L x) (v i) = _
      rw [c.lower, hx, (c.H_lower i x h0).1, sub_zero]
    · change k (L x) (v i) = _
      rw [c.upper, hx, hw', (c.H_lower i x h0).2, add_zero]

end ProductRigidity
