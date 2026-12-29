module
public import Proofs.Homogenize
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Two
open Function Classical Set

open scoped commutatorElement

variable {G : Type} [Group G] {p : G → ℝ} {d : ℝ}

/-- Euclidean algorithm on the two shifts. The Nielsen moves preserve
the commutator up to inversion. -/
theorem nielsen (hp : Homog p) (π : G →* Multiplicative ℤ)
    (h : ∀ a b : G, π b = 1 → |p ⁅a,b⁆| ≤ d) (x y : G) : |p ⁅x,y⁆| ≤ d := by
  let t (a : G) := (π a).toAdd
  have swap (a b : G) : |p ⁅a,b⁆| = |p ⁅b,a⁆| := by
    rw [show ⁅a,b⁆ = ⁅b,a⁆⁻¹ by simp only [commutatorElement_def];group,hp.inv,abs_neg]
  suffices H : ∀ n : ℕ, ∀ a b : G, (t a).natAbs + (t b).natAbs < n → |p ⁅a,b⁆| ≤ d from
    H _ x y (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a b hn;omega
  | succ n ih =>
    have step (a b : G) (hn : (t a).natAbs + (t b).natAbs < n+1)
        (hle : (t a).natAbs ≤ (t b).natAbs) : |p ⁅a,b⁆| ≤ d := by
      by_cases ha : t a = 0
      · rw [swap]
        exact h b a (Multiplicative.toAdd.injective ha)
      have e1 : t (b*a) = t b+t a := by unfold t;rw [map_mul];rfl
      have e2 : t (b*a⁻¹) = t b-t a := by unfold t;rw [map_mul,map_inv,sub_eq_add_neg];rfl
      by_cases hh : (t (b*a)).natAbs < (t b).natAbs
      · rw [show ⁅a,b⁆ = ⁅a,b*a⁆ by simp only [commutatorElement_def];group]
        apply ih;omega
      rw [show ⁅a,b⁆ = ⁅a,b*a⁻¹⁆ by simp only [commutatorElement_def];group]
      apply ih;omega
    intro a b hn
    rcases le_total (t a).natAbs (t b).natAbs with h|h
    · exact step a b hn h
    · rw [swap];exact step b a (by omega) h

theorem cyclic (π : G →* Multiplicative ℤ) (q : G → ℝ) (hd : 0 ≤ d)
    (hb : Bound q d) (hh : ∀ g, π g=1 → ∀ n : ℕ, q (g^n) = n*q g) :
    ∃ p : G → ℝ, Homog p ∧ Bound p d ∧ ∀ g, π g=1 → p g=q g := by
  have h0 := hh 1 (map_one _) 0
  simp at h0
  obtain ⟨p,hp,hb',he⟩ := homogenize hb hd h0
  have he' (g : G) (hg : π g=1) := he g (hh g hg)
  refine ⟨p,hp,sharp hp hb' (nielsen hp π ?_),he'⟩
  intro a b h
  have ht := hb (a*b*a⁻¹) b⁻¹
  rw [← he' _ (by simp [h]),← he' b⁻¹ (by simp [h]),
    ← he' (a*b*a⁻¹*b⁻¹) (by simp [h]),hp.conj,hp.inv,add_neg_cancel,zero_sub,abs_neg] at ht
  exact ht

theorem dual_of_homog (hp : Homog p) (hd : Bound p d) : QM d (Finsupp.linearCombination ℝ p) := by
  have he (x : G) : Finsupp.linearCombination ℝ p (atom x)=p x := by simp [atom]
  constructor
  · intro x n;rw [he,he,hp.power]
  · intro g x;rw [he,he,hp.conj]
  · intro x y;rw [he,he,he];exact hd x y

end DiagonalAmalgam.Two
end
