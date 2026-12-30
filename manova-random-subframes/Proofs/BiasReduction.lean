module

public import Proofs.BiasMark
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
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} [NeZero j] {f : Fin j → V} {S : Finset V}

def markedTerm (f : Fin j → V) (S : Finset V) (u : Scenario a) :=
  (u.ψ/u.L)^j * phaseSum u.Q f *
    (productWeight u.p (degree f) S * moment u.m u.n u.p S.card)

def mainTerm (f : Fin j → V) (S : Finset V) (u : Scenario a) :=
  (u.ψ^j * productWeight u.p (degree f) S) * u.μ S.card * normalizedPhase u f

theorem normalized_term (u : Scenario a) {d : ℕ} (h : j + S.card = 2*Fintype.card V + d) :
    markedTerm f S u = mainTerm f S u * (u.L:ℂ)⁻¹ ^ d := by
  have hn := u.L_nz
  rw [markedTerm,mainTerm,normalizedPhase,Scenario.μ,div_pow,inv_pow]
  field_simp
  have he : (u.L:ℂ)^j * (u.L:ℂ)^S.card = (u.L:ℂ)^(2*Fintype.card V) * (u.L:ℂ)^d := by
    rw [←pow_add,h,pow_add]
  linear_combination -(u.ψ^j*phaseSum u.Q f*productWeight u.p (degree f) S*
    moment u.m u.n u.p S.card)*he

omit [NeZero j] in
theorem bit_bound (a : ℝ) (f : Fin j → V) (S : Finset V) :
    Bound (fun u : Scenario a => u.ψ^j * productWeight u.p (degree f) S) :=
  ((Scenario.scalar_bound a).pow j).mul
    (Bound.of_le (2^Fintype.card V) fun u => product_bound u.density _ _)

theorem main_bound (a : ℝ) (f : Fin j → V) (S : Finset V) :
    Bound (mainTerm (a:=a) f S) :=
  ((bit_bound a f S).mul (Scenario.μ_bound a _)).mul (normalized_bound a f)

theorem marked_small (a : ℝ) (hf : Surjective f) (ht : ¬ (thin f ∧ S=singletons f)) :
    Near (markedTerm (a:=a) f S) (fun _ => 0) := by
  by_cases hs : singletons f ⊆ S
  · have hh := strict_degree hf hs ht
    let d := j+S.card-2*Fintype.card V
    have hd : 0 < d := by unfold d;omega
    have he : j+S.card=2*Fintype.card V+d := by unfold d;omega
    apply Near.zero.mpr
    have hv := (Linv a).pow d
    rw [zero_pow hd.ne'] at hv
    exact ((main_bound a f S).zero hv).congr (fun _ => (normalized_term _ he).symm)
  exact Near.of_eq fun u => by rw [markedTerm,product_zero _ hs,zero_mul,mul_zero]

theorem reduce_pattern (a : ℝ) (hf : Surjective f) :
    Near (fun u : Scenario a => piece u (Setoid.ker f))
      (fun u => if thin f then mainTerm f (singletons f) u else 0) := by
  let G (S : Finset V) (u : Scenario a) := if thin f ∧ S=singletons f then mainTerm f S u else 0
  have hh (S : Finset V) (_ : S ∈ univ) : Near (markedTerm f S) (G S) := by
    by_cases h : thin f ∧ S=singletons f
    · obtain ⟨ht,rfl⟩ := h
      have he : j+(singletons f).card = 2*Fintype.card V + 0 := by rw [thin_count hf ht,add_zero]
      exact Near.of_eq fun u => by rw [normalized_term _ he];simp [G,ht]
    simp only [G,ite_eq_right h]
    exact marked_small a hf h
  refine (Near.of_eq (g:=fun u => ∑ S, markedTerm f S u) ?_).trans
    ((Near.sum univ _ _ hh).trans (Near.of_eq ?_))
  · intro u;rw [piece_factor _ hf,Finset.mul_sum];rfl
  intro u
  by_cases ht : thin f <;> simp [G,ht]


end Bias

end ManovaMoments
