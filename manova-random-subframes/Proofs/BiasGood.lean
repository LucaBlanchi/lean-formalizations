module

public import Proofs.BiasReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} [NeZero j] {f : Fin j → V}

def good (f : Fin j → V) := proper f ∧ thin f ∧ ∀ i, repeated f i

theorem bad_piece (a : ℝ) (hf : Surjective f) (h : ¬good f ∨ j%2=1) :
    Near (fun u : Scenario a => piece u (Setoid.ker f)) (fun _ => 0) := by
  by_cases hp : proper f
  · apply (reduce_pattern a hf).trans
    by_cases ht : thin f
    · simp only [ite_eq_left ht]
      apply Near.zero.mpr
      rcases h with h | ho
      · have hh : ¬∀ i, repeated f i := fun hs => h ⟨hp,ht,hs⟩
        obtain ⟨i,hi⟩ := not_forall.mp hh
        exact ((bit_bound a f _).mul (Scenario.μ_bound a _)).zero (unique_edge a hp i hi)
      have hd := thin_count hf ht
      have hh := (bit_bound a f (singletons f)).zero
        (Scenario.μ_odd a (singletons f).card (by omega))
      simp only [mainTerm]
      simp_rw [mul_comm _ (normalizedPhase _ f)]
      exact (normalized_bound a f).zero hh
    simp only [ite_eq_right ht]
    exact Near.refl _
  unfold proper at hp
  push Not at hp
  obtain ⟨i,hi⟩ := hp
  apply Near.of_eq
  intro u
  have he (e : V ↪ u.I) : edges u.Q (e ∘ f) = 0 := by
    exact prod_eq_zero (mem_univ i) (by simp only [Function.comp_apply,hi,u.phases.diag])
  rw [piece_factor _ hf,phaseSum,sum_eq_zero (fun e _ => he e),mul_zero,zero_mul]

variable {r : ℕ} [NeZero (2*r)] {w : Fin (2*r) → V}

theorem piece_doubled (a : ℝ) (hf : Surjective w) (ht : thin w)
    (hs : (singletons w).card = 0) :
    Near (fun u : Scenario a => piece u (Setoid.ker w))
      (fun u => (u.x:ℂ)^r * normalizedPhase u w) := by
  have hd : Fintype.card V = r := by have := thin_count hf ht;omega
  apply (reduce_pattern a hf).trans
  exact Near.of_eq fun u => by
    rw [ite_eq_left ht,mainTerm,hs,u.μ_zero,mul_one,product_top _ hf ht,hs,hd,
      Nat.sub_zero,pow_mul,←mul_pow,u.scalar_weight]

theorem piece_path (a : ℝ) (hf : Surjective w) (ht : thin w)
    (hs : (singletons w).card = 2) :
    Near (fun u : Scenario a => piece u (Setoid.ker w))
      (fun u => -(fixedTerm u.m:ℂ)*(u.x:ℂ)^r * normalizedPhase u w) := by
  have hd : Fintype.card V - 2 + 1 = r := by
    have := thin_count hf ht
    have := card_le_univ (singletons w)
    omega
  apply (reduce_pattern a hf).trans
  apply Near.of_eq
  intro u
  rw [ite_eq_left ht,mainTerm,hs,u.μ_two,product_top _ hf ht,hs,pow_mul,←u.scalar_weight,
    mul_pow]
  have he : bernVar u.p ^ r = bernVar u.p ^ (Fintype.card V - 2) * bernVar u.p := by
    rw [←pow_succ,hd]
  rw [he]; ring

omit [DecidableEq V] in
theorem phase_one (a : ℝ) (h : ∀ (u : Scenario a) (e : V ↪ u.I), edges u.Q (e ∘ f) = 1) :
    Tendsto (fun u : Scenario a => normalizedPhase u f) (limit a) (𝓝 1) := by
  simpa only [Complex.ofReal_one] using ((factorial_limit a (Fintype.card V)).ofReal.congr
    (f₂:=fun u => normalizedPhase u f) (fun u => by
      rw [normalizedPhase,phaseSum,sum_congr rfl fun e _ => h u e,sum_const,card_univ,
        nsmul_eq_mul,mul_one,Fintype.card_embedding_eq,pow_mul,u.L_sqC]
      push_cast;rfl))


end Bias

end ManovaMoments
