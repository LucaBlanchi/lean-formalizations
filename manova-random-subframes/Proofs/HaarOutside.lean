module

public import Proofs.HaarEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

open Real

def outside (A B : Submodule ℝ E) (a b : ℝ) :=
  overflow A B b ∪ overflow A Bᗮ (1-a)

theorem outside_meas (A B : Submodule ℝ E) (a b : ℝ) :
    MeasurableSet (outside A B a b) := (overflow_meas ..).union (overflow_meas ..)

theorem inside {T : Rot E} (ht : T ∉ outside A B a b) (hx : x ∈ A) :
    a*‖x‖^2 ≤ energy B (act T x) ∧ energy B (act T x) ≤ b*‖x‖^2 := by
  constructor
  · have hh : energy Bᗮ (act T x) ≤ (1-a)*‖x‖^2 :=
      le_of_not_gt fun h => ht (Or.inr ⟨x,hx,h⟩)
    have he := B.norm_sq_eq_add_norm_sq_starProjection (act T x)
    rw [norm_act] at he
    unfold energy at *
    linarith
  exact le_of_not_gt fun h => ht (Or.inl ⟨x,hx,h⟩)

theorem weight_nonneg (S : Set (Rot E)) (T : Rot E) : 0 ≤ weight S T := by
  rw [weight,Set.indicator]
  split <;> norm_num

theorem mass_union {S D : Set (Rot E)} (hS : MeasurableSet S) (hD : MeasurableSet D) :
    mass (S ∪ D) ≤ mass S + mass D := by
  have hs := integrable_weight _ hS
  have hd := integrable_weight _ hD
  rw [mass,mass,mass,←integral_add hs hd]
  refine integral_mono (integrable_weight _ (hS.union hD)) (hs.add hd) ?_
  intro T
  change weight (S ∪ D) T ≤ weight S T + weight D T
  by_cases hh : T ∈ S <;> by_cases he : T ∈ D <;> simp [weight,hh,he]

def PairRapid (γ p a b : ℝ) :=
  ∃ η c : ℝ, 0<η ∧ 0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (A B : Submodule ℝ V), finrank ℝ V=n →
      (finrank ℝ A:ℝ) ≤ (p+η)*n → |(finrank ℝ B:ℝ)-γ*n| ≤ η*n →
      mass (outside A B a b) ≤ exp (-c*n)

theorem pairRapid (hl : Rapid (1-γ) p (1-a)) (hr : Rapid γ p b) : PairRapid γ p a b := by
  obtain ⟨d,c,hd,hc,hl⟩ := hl
  obtain ⟨e,f,he,hf,hr⟩ := hr
  obtain ⟨r,hr',hh⟩ := Sampling.absorb hf hc
  refine ⟨min d e,r,lt_min hd he,hr',?_⟩
  filter_upwards [hl,hr,tendsto_natCast_atTop_atTop.eventually hh] with n hl' hu' hx
  intro V _ _ _ A B hn ha hb
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have hd' := mul_le_mul_of_nonneg_right (min_le_left d e) (Nat.cast_nonneg n)
  have he' := mul_le_mul_of_nonneg_right (min_le_right d e) (Nat.cast_nonneg n)
  have hn' : (finrank ℝ B:ℝ)+finrank ℝ Bᗮ=n := by
    exact_mod_cast B.finrank_add_finrank_orthogonal.trans hn
  refine (mass_union (overflow_meas ..) (overflow_meas ..)).trans
    ((add_le_add (hu' A B hn (by linarith) (by linarith))
      (hl' A Bᗮ hn (by linarith) (by linarith))).trans (le_trans ?_ hx))
  apply add_le_add <;> apply le_trans (b:=(_+1)*_) (le_mul_of_one_le_left
    (exp_pos _).le (show 1 ≤ (n:ℝ)+1 by simp)) <;>
    exact mul_le_mul_of_nonneg_left (by linarith [exp_pos (-f*(n:ℝ)),exp_pos (-c*(n:ℝ))])
      (by positivity)


end Haar

end ManovaMoments
