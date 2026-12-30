module

public import Proofs.Stabilize.Bounded

/-! The stable polynomial criterion and eventual first minimizing step. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Polynomial Simulation
open scoped Classical

variable {p : ℤ[X]}

theorem diverges (hp : p.Monic) (hd : 0 < p.natDegree)
    (h : ¬ ∃ j : ℕ, PositiveCoeffs (p^(2^j))) (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, t+C < stableLength (input p t) := by
  by_contra! e
  obtain ⟨j,f,_⟩ := recurring hp hd e
  exact h ⟨j,f⟩

theorem permanent (hp : p.Monic) (hd : 0 < p.natDegree)
    (h : ∃ j : ℕ, PositiveCoeffs (p^(2^j))) :
    ∃ B j : ℕ, PositiveCoeffs (p^(2^j)) ∧ ∀ᶠ t : ℕ in atTop,
      stableLength (input p t) = t+B ∧ length ((input p t)^(2^j)) = t+B+j ∧
        ∀ k < j, t+B+k < length ((input p t)^(2^k)) := by
  let R (B : ℕ) := ∃ᶠ t : ℕ in atTop, stableLength (input p t) ≤ t+B
  have ex : ∃ B, R B := by
    obtain ⟨i,q⟩ := h
    obtain ⟨B,hB⟩ := fixed_cost hp hd i q
    refine ⟨B,Eventually.frequently ?_⟩
    filter_upwards [hB,scale_lower hp hd] with t ht he
    have := cost_mono he.1 i
    omega
  let B := Nat.find ex
  have b : R B := Nat.find_spec ex
  have low : ∀ᶠ t : ℕ in atTop, t+B ≤ stableLength (input p t) := by
    by_cases hz : B = 0
    · simpa only [hz,Nat.add_zero] using (scale_lower hp hd).mono fun _ e => e.2
    have ne : ¬ R (B-1) := Nat.find_min ex (show B-1 < B by omega)
    filter_upwards [not_frequently.mp ne] with t ht
    omega
  obtain ⟨J,hJ,upper⟩ := recurring hp hd b
  obtain ⟨A,j,_,pos,hj⟩ := polynomial_horizon hp hd hJ
  refine ⟨B,j,pos,?_⟩
  filter_upwards [low,upper,hj,scale_lower hp hd] with t l u h s
  have v := cost_mono s.1 J
  have ab : A = B := by omega
  subst A
  exact ⟨by omega,h.2⟩

end AMC.Stabilize
