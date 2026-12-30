module

public import Proofs.BiasPeriodic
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
open scoped Fin.CommRing
variable {r : ℕ} [NeZero r] {V : Type} [DecidableEq V] {f : Cycle r → V}

omit [DecidableEq ι] in
theorem periodic_edge [Nonempty ι] (Q : Mat ι) (w : Fin r → ι) :
    edges Q (w ∘ project) = (Fintype.card ι:ℂ)^r * edges (square Q) w := by
  have hn : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh (i : Cycle r) : Q (w (project i)) (w (project (i+1))) =
      Q (w (project i)) (w (project i + 1)) := by rw [project_next]
  simp only [edges,Function.comp_apply,hh,square,of_apply,prod_div_distrib,prod_const,
    card_univ,Fintype.card_fin,mul_div_cancel₀ _ (pow_ne_zero _ hn)]
  rw [←prod_fiberwise univ (@project r)]
  refine prod_congr rfl fun x _ => ?_
  have hd := degree_double r x
  unfold degree at hd
  rw [prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]),prod_const,hd]

theorem total_periodic (u : Scenario a) (r : ℕ) [NeZero r] :
    totalPhase u (@project r) = (u.n:ℂ)^r * loopTerm u.Q r := by
  rw [totalPhase,loopTerm,ite_eq_right (NeZero.ne _),trace_words,Finset.mul_sum]
  exact sum_congr rfl fun w _ => periodic_edge u.Q w

theorem loop_bound (a : ℝ) (r : ℕ) [NeZero r] :
    Bound (fun u : Scenario a => loopTerm u.Q r) := by
  refine Bound.of_le 1 fun u => ?_
  have hn : 0 < (u.n:ℝ) := zero_lt_one.trans u.frame.large
  have hh : ‖totalPhase u (@project r)‖ ≤ (u.n:ℝ)^r := by
    refine (norm_sum_le ..).trans ((sum_le_sum
      (fun (w : Fin r → u.I) _ => u.phases.edges_bound (w ∘ project))).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow];rfl
  rw [total_periodic,norm_mul,norm_pow,Complex.norm_natCast] at hh
  exact (mul_le_mul_iff_right₀ (pow_pos hn r)).mp (by rwa [mul_one])

theorem near_loop (a : ℝ) (r : ℕ) [NeZero r] :
    Near (fun u : Scenario a => normalizedPhase u (@project r)) (fun u => loopTerm u.Q r) := by
  apply (approx_total a _).trans
  have he : Near (fun u : Scenario a => (u.n:ℂ)^r / ((u.n:ℂ)-1)^r) (fun _ => 1) := by
    unfold Near
    simpa using (powers_limit a r).ofReal.sub_const 1
  simpa only [one_mul] using
    (Near.of_eq (f:=fun u : Scenario a => totalPhase u (@project r) / (u.L:ℂ)^(2*Fintype.card (Fin r)))
      (g:=fun u => ((u.n:ℂ)^r / ((u.n:ℂ)-1)^r)*loopTerm u.Q r)
      (fun u => by rw [total_periodic,Fintype.card_fin,pow_mul,u.L_sqC,div_mul_eq_mul_div])).trans
        (he.mul_right (loop_bound a r))

theorem piece_loop (a : ℝ) (r : ℕ) [NeZero r] :
    Near (fun u : Scenario a => piece u (periodic r))
      (fun u => (u.x:ℂ)^r * loopTerm u.Q r) := by
  have ht : thin (@project r) := fun x => (degree_double r x).le
  have hs : singletons (@project r) = ∅ := by ext;simp [single_iff,degree_double]
  exact (piece_doubled a (project_surj r) ht (by rw [hs,card_empty])).trans
    ((near_loop a r).mul_left ((Bound.of_le 1 fun u => u.x_norm).pow r))


end Bias

end ManovaMoments
