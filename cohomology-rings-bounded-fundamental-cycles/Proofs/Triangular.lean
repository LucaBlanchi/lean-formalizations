module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

namespace ProductRigidity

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

theorem one_step {d : V →L[K] V} {q : W →L[K] W} {P : V →L[K] W}
    {A : Submodule K V} {B : Submodule K W} {U : Submodule K V} {J : Submodule K W}
    (h : Compatible d q P A B U J)
    {a : V} {b : W} (ha : a ∈ A) (hb : b ∈ B) (hz : d a = 0) (hy : q b = P a) :
    ∃ u ∈ U, ∃ w ∈ J, d u = a ∧ P u + q w = b := by
  obtain ⟨x, hx, dx⟩ := h.2.1 a ha hz ⟨b, hb, hy⟩
  have hc : q (b - P x) = 0 := by rw [map_sub, (h.1 x hx).2, dx, hy, sub_self]
  obtain ⟨v, hv, dv, w, hw, hw'⟩ := h.2.2 (b - P x) (B.sub_mem hb (h.1 x hx).1) hc
  refine ⟨x + v, U.add_mem hx hv, w, hw, by rw [map_add, dx, dv, add_zero], ?_⟩
  rw [map_add, ← hw']
  abel

variable {n : ℕ}

/-- Vanishing on the first k generators. -/
def Earlier (a : Fin n → F →L[K] V) (b : Fin n → F →L[K] W) (k : ℕ) (y : F) : Prop :=
  ∀ j : Fin n, j.val < k → a j y = 0 ∧ b j y = 0

/-- Triangularity of the defect maps in generator coordinates. The upper
differential R tests the two closedness equations. The lower differential L
acts on a correction based at a single generator by the two diagonal blocks. -/
def Triangular (L : E →L[K] F) (R : F →L[K] G)
    (d : V →L[K] V) (q : W →L[K] W) (P : V →L[K] W)
    (a : Fin n → F →L[K] V) (b : Fin n → F →L[K] W)
    (A U : Fin n → Submodule K V) (B J : Fin n → Submodule K W) : Prop :=
  (∀ y, Earlier a b n y → y = 0) ∧
  (∀ i, Compatible d q P (A i) (B i) (U i) (J i)) ∧
  (∀ i y, R y = 0 → Earlier a b i.val y →
    a i y ∈ A i ∧ b i y ∈ B i ∧ d (a i y) = 0 ∧ q (b i y) = P (a i y)) ∧
  (∀ i, ∀ u ∈ U i, ∀ w ∈ J i, ∃ x, Earlier a b i.val (L x) ∧
    a i (L x) = d u ∧ b i (L x) = P u + q w)

theorem triangular_exact {L : E →L[K] F} {R : F →L[K] G}
    {d : V →L[K] V} {q : W →L[K] W} {P : V →L[K] W}
    {a : Fin n → F →L[K] V} {b : Fin n → F →L[K] W}
    {A U : Fin n → Submodule K V} {B J : Fin n → Submodule K W}
    (hc : ∀ x, R (L x) = 0) (ht : Triangular L R d q P a b A U B J)
    (y : F) (hy : R y = 0) : ∃ x, L x = y := by
  have aux : ∀ k ≤ n, ∃ x, Earlier a b k (y - L x) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hk)
      have hr : R (y - L x) = 0 := by rw [map_sub, hc, hy, sub_self]
      obtain ⟨ha, hb, hz, he⟩ := ht.2.2.1 i _ hr hx
      obtain ⟨u, hu, w, hw, h1, h2⟩ := one_step (ht.2.1 i) ha hb hz he
      obtain ⟨z, h0, h3, h4⟩ := ht.2.2.2 i u hu w hw
      refine ⟨x + z, ?_⟩
      rw [map_add, ← sub_sub]
      intro j hj
      rw [map_sub (a j), map_sub (b j)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · rw [(hx j hj').1, (hx j hj').2, (h0 j hj').1, (h0 j hj').2]
        simp
      · have ji : j = i := Fin.ext hj'
        rw [ji, h3, h4, h1, h2, sub_self, sub_self]
        exact ⟨rfl, rfl⟩
  obtain ⟨x, hx⟩ := aux n le_rfl
  exact ⟨x, (sub_eq_zero.mp (ht.1 _ hx)).symm⟩

end ProductRigidity
