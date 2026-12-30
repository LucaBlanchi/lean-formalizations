module

public import Proofs.Stabilize.Collapse
import Mathlib.Tactic.Positivity

/-! A bounded offset test requires only one fixed power of the polynomial.
This also gives the first minimizing exponent without a growth assumption. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Polynomial Simulation
open scoped Classical

variable {p : ℤ[X]} {C : ℕ}

lemma large_of_id {t : Seq} (h : ∀ i, i ≤ t i) : Large t :=
  tendsto_atTop_mono h (tendsto_id.mono_left Nat.hyperfilter_le_atTop)

lemma bound_steps (hp : p.Monic) (hd : 0 < p.natDegree) (C : ℕ) :
    ∃ J : ℕ, ∀ᶠ t : ℕ in atTop, ∀ h : ℕ, J < h →
      length ((input p t)^(2^h)) ≤ t+C+h →
      length ((input p t)^(2^(h-1))) ≤ t+C+(h-1) := by
  by_contra! h
  have pick (i : ℕ) : ∃ t ≥ i, ∃ k > i, length ((input p t)^(2^k)) ≤ t+C+k ∧
      t+C+(k-1) < length ((input p t)^(2^(k-1))) := by
    obtain ⟨t,ht,ht'⟩ := frequently_atTop.mp (h i) i
    exact ⟨t,ht,ht'⟩
  choose t ht H hH len bad using pick
  obtain ⟨n,hn⟩ := (collapse hp hd (large_of_id ht) (large_of_id (t:=H) fun i => (hH i).le)
    (Eventually.of_forall len)).exists
  exact (bad n).not_ge hn

lemma horizon (hp : p.Monic) (hd : 0 < p.natDegree) (C : ℕ) :
    ∃ J : ℕ, ∀ᶠ t : ℕ in atTop, stableLength (input p t) ≤ t+C ↔
      length ((input p t)^(2^J)) ≤ t+C+J := by
  obtain ⟨J,hJ⟩ := bound_steps hp hd C
  refine ⟨J,?_⟩
  filter_upwards [hJ,scale_lower hp hd] with t ht u
  constructor
  · intro l
    obtain ⟨k,e,hk⟩ := ((stable_eventually u.1).and (eventually_ge_atTop J)).exists
    have reduce (i : ℕ) (g : J ≤ i) (h : length (input p t^(2^i)) ≤ t+C+i) :
        length (input p t^(2^J)) ≤ t+C+J := by
      induction i,g using Nat.le_induction with
      | base => exact h
      | succ i g ih => exact ih (ht _ (Nat.lt_succ_of_le g) h)
    exact reduce k hk (by omega)
  intro h
  have := cost_mono u.1 J
  omega

lemma recurring (hp : p.Monic) (hd : 0 < p.natDegree)
    (h : ∃ᶠ t : ℕ in atTop, stableLength (input p t) ≤ t+C) :
    ∃ J : ℕ, PositiveCoeffs (p^(2^J)) ∧ ∀ᶠ t : ℕ in atTop,
      length ((input p t)^(2^J)) ≤ t+C+J := by
  obtain ⟨J,hJ⟩ := horizon hp hd C
  have r : ∃ᶠ t : ℕ in atTop, length (input (p^(2^J)) t) ≤ t+(C+J) := by
    refine (h.and_eventually (hJ.and (powers_input hp hd))).mono ?_
    rintro t ⟨b,e,f⟩;rw [f,←add_assoc];exact e.mp b
  obtain ⟨q,g⟩ := pump (hp.pow _) (by rw [natDegree_pow];positivity) _ r
  refine ⟨J,q,?_⟩
  filter_upwards [g,powers_input hp hd] with t ht he
  rwa [he,←add_assoc] at ht

end AMC.Stabilize
