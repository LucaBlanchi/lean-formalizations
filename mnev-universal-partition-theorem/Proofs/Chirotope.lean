module

public import Proofs.Statement

@[expose] public noncomputable section

namespace Mnev
variable {E : Type}

/-- The product of two signs is nonnegative. -/
def CompatibleSigns (s t : Ordering) : Prop := s = .eq ∨ t = .eq ∨ s = t

/-- Rank-three chirotope axioms (full six-entry exchange), simplicity and
acyclicity. The last condition rules out positive fundamental circuits:
in a positive basis at least one of the three substitution minors is
positive, even if some of the other minors vanish. -/
structure SimpleAcyclic (χ : E → E → E → Ordering) : Prop where
  nonzero : ∃ a b c, χ a b c = .gt
  cyclic : ∀ a b c, χ a b c = χ b c a
  reverse : ∀ a b c, χ a b c = (χ b a c).swap
  repeated : ∀ a b, χ a a b = .eq
  exchange : ∀ x y z a b c,
    CompatibleSigns (χ a y z) (χ x b c) →
    CompatibleSigns (χ b y z) (χ a x c) →
    CompatibleSigns (χ c y z) (χ a b x) →
    CompatibleSigns (χ x y z) (χ a b c)
  simple : ∀ i j, i ≠ j → ∃ k, χ i j k ≠ .eq
  acyclic : ∀ x a b c, χ a b c = .gt →
    χ x b c = .gt ∨ χ a x c = .gt ∨ χ a b x = .gt

lemma compatible_iff (x y : ℝ) : CompatibleSigns (sgn x) (sgn y) ↔ 0 ≤ x*y := by
  rcases lt_trichotomy x 0 with hx|rfl|hx <;>
    rcases lt_trichotomy y 0 with hy|rfl|hy <;>
    simp [CompatibleSigns, *, sgn, show ∀ a : ℝ, 0 < a → ¬a < 0 from fun _ h => h.not_gt,
      show ∀ a : ℝ, 0 < a → a ≠ 0 from fun _ h => h.ne'] <;> nlinarith

lemma LocalSix.chirotope {χ : E → E → E → Ordering} (h : LocalSix χ)
    (basis : ∃ a b c, χ a b c = .gt) (simple : ∀ i j, i ≠ j → ∃ k, χ i j k ≠ .eq) :
    SimpleAcyclic χ := by
  classical
  have six (x y z a b c : E) : ∃ p : E → H,
      ∀ i ∈ ({x,y,z,a,b,c} : Finset E), ∀ j ∈ ({x,y,z,a,b,c} : Finset E),
      ∀ k ∈ ({x,y,z,a,b,c} : Finset E), χ i j k = tri (p i) (p j) (p k) := by
    obtain ⟨p,hp⟩ := h {x,y,z,a,b,c} (by
      repeat' (refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
      simp)
    exact ⟨fun i => lift (p i),fun i hi j hj k hk =>
      (hp i hi j hj k hk).symm.trans (orient_lift _ _ _).symm⟩
  refine ⟨basis,?_,?_,?_,?_,simple,?_⟩
  · intro a b c
    obtain ⟨p,e⟩ := six a b c a b c
    rw [e a (by simp) b (by simp) c (by simp),e b (by simp) c (by simp) a (by simp),rot]
  · intro a b c
    obtain ⟨p,e⟩ := six a b c a b c
    rw [e a (by simp) b (by simp) c (by simp),e b (by simp) a (by simp) c (by simp),swap]
  · intro a b
    obtain ⟨p,e⟩ := six a a b a a b
    rw [e a (by simp) a (by simp) b (by simp),dup]
  · intro x y z a b c
    obtain ⟨p,e⟩ := six x y z a b c
    rw [e a (by simp) y (by simp) z (by simp),
        e x (by simp) b (by simp) c (by simp),
        e b (by simp) y (by simp) z (by simp),
        e a (by simp) x (by simp) c (by simp),
        e c (by simp) y (by simp) z (by simp),
        e a (by simp) b (by simp) x (by simp),
        e x (by simp) y (by simp) z (by simp),
        e a (by simp) b (by simp) c (by simp)]
    simp only [tri,compatible_iff]
    intro h₁ h₂ h₃
    convert add_nonneg (add_nonneg h₁ h₂) h₃ using 1
    unfold det
    ring
  · intro x a b c
    obtain ⟨p,e⟩ := h {x,a,b,c} (by
      repeat' (refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
      simp)
    rw [← e a (by simp) b (by simp) c (by simp),← e x (by simp) b (by simp) c (by simp),
        ← e a (by simp) x (by simp) c (by simp),← e a (by simp) b (by simp) x (by simp)]
    simp only [orient,pos_iff]
    intro hp
    by_contra! hneg
    linarith

end Mnev
