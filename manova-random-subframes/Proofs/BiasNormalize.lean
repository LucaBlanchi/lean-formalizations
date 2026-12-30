module

public import Proofs.BiasPatterns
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

variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} [NeZero j] {Q : Mat ι}

omit [Fintype ι] [DecidableEq ι] in
theorem Phases.edges_bound (h : Phases Q) (w : Fin j → ι) : ‖edges Q w‖ ≤ 1 := by
  rw [edges,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => h.norm_le ..)

omit [DecidableEq ι] [DecidableEq V] in
theorem Phases.phase_sum_bound (h : Phases Q) (f : Fin j → V) :
    ‖phaseSum Q f‖ ≤ (Fintype.card ι:ℝ)^Fintype.card V := by
  refine (norm_sum_le ..).trans ((sum_le_sum (fun (e : V ↪ ι) _ => h.edges_bound (e ∘ f))).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_embedding_eq]
  exact_mod_cast Nat.descFactorial_le_pow _ _

theorem factorial_limit (a : ℝ) (v : ℕ) :
    Tendsto (fun u : Scenario a => (u.n.descFactorial v:ℝ)/((u.n:ℝ)-1)^v) (limit a) (𝓝 1) := by
  induction v with
  | zero => simp [tendsto_const_nhds]
  | succ v ih =>
    have hh := (ratio_limit a v 1).mul ih
    rw [one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [(large_limit a).eventually (eventually_ge_atTop v)] with u hu
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hu,pow_succ',div_mul_div_comm]

theorem powers_limit (a : ℝ) (v : ℕ) :
    Tendsto (fun u : Scenario a => (u.n:ℝ)^v/((u.n:ℝ)-1)^v) (limit a) (𝓝 1) := by
  simpa only [sub_zero,div_pow,one_pow] using (ratio_limit a 0 1).pow v

def normalizedPhase (u : Scenario a) (f : Fin j → V) :=
  phaseSum u.Q f / (u.L:ℂ)^(2*Fintype.card V)

omit [DecidableEq V] in
theorem normalize_norm (u : Scenario a) (f : Fin j → V) :
    ‖normalizedPhase u f‖ = ‖phaseSum u.Q f‖ / ((u.n:ℝ)-1) ^ Fintype.card V := by
  rw [normalizedPhase,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.L_pos,
    pow_mul,u.L_sq]

omit [DecidableEq V] in
theorem normalized_bound (a : ℝ) (f : Fin j → V) :
    Bound (fun u : Scenario a => normalizedPhase u f) := by
  refine ⟨2,?_⟩
  filter_upwards [(powers_limit a (Fintype.card V)).eventually (gt_mem_nhds one_lt_two)] with u hu
  rw [normalize_norm]
  exact le_trans (div_le_div_of_nonneg_right (u.phases.phase_sum_bound f)
    (pow_nonneg (sub_pos.mpr u.frame.large).le _)) (le_of_lt hu)

def totalPhase (u : Scenario a) (f : Fin j → V) :=
  ∑ w : V → u.I, edges u.Q (w ∘ f)

theorem exclude_collisions (u : Scenario a) (f : Fin j → V) :
    ‖totalPhase u f - phaseSum u.Q f‖ ≤ (u.n:ℝ)^Fintype.card V - u.n.descFactorial (Fintype.card V) := by
  let c : (V ↪ u.I) ↪ (V → u.I) := ⟨fun e => e,fun _ _ h => Embedding.ext (congrFun h)⟩
  let S := univ.map c
  have he : phaseSum u.Q f = ∑ w ∈ S, edges u.Q (w ∘ f) := by
    rw [show S = _ from rfl,Finset.sum_map];rfl
  rw [totalPhase,he,←sum_compl_add_sum S,add_sub_cancel_right]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun e _ => u.phases.edges_bound (e ∘ f))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_compl,Nat.cast_sub (card_le_univ _),
    Fintype.card_fun,Nat.cast_pow]
  unfold S
  rw [card_map,card_univ,Fintype.card_embedding_eq];rfl

theorem approx_total (a : ℝ) (f : Fin j → V) :
    Near (fun u : Scenario a => normalizedPhase u f)
      (fun u => totalPhase u f / (u.L:ℂ)^(2*Fintype.card V)) := by
  apply Near.symm
  have he := (powers_limit a (Fintype.card V)).sub (factorial_limit a (Fintype.card V))
  rw [sub_self] at he
  unfold Near
  refine squeeze_zero_norm (fun u => ?_) he
  dsimp only
  rw [normalizedPhase,←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos u.L_pos,pow_mul,u.L_sq,←sub_div]
  exact div_le_div_of_nonneg_right (exclude_collisions u f) (pow_nonneg (sub_pos.mpr u.frame.large).le _)


end Bias

end ManovaMoments
