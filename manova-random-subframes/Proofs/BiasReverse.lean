module

public import Proofs.BiasMultiplicity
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
variable {i d k : Cycle r} {b : Bool}

open scoped Classical

theorem reverse_edges (u : Scenario a) (d : Cycle r) (hb : b → 1 < r)
    (e : Quotient (relation d b) ↪ u.I) :
    edges u.Q (e ∘ reflectWord d b) = 1 := by
  let g (i : Cycle r) := d+d-(i+1)
  have he (i : Cycle r) : reflectWord d b (g i) = reflectWord d b (i+1) :=
    (reflect_flip _ _ _).symm
  have hh (i : Cycle r) : reflectWord d b (g i + 1) = reflectWord d b i := by
    rw [show g i + 1=d+d-i by unfold g;abel]
    exact (reflect_flip _ _ _).symm
  refine prod_ninvolution g (fun i => ?_) (fun i _ h => ?_) (fun _ => mem_univ _) (fun i => ?_)
  · simp only [Function.comp_apply,he,hh]
    exact u.phases.real_edge (e.injective.ne (reflect_proper d hb i))
  · exact reflect_proper d hb i (by simpa only [h] using he i)
  unfold g;abel

theorem reflected_limit (a : ℝ) (d : Cycle r) (hb : b → 1 < r) :
    Near (fun u : Scenario a => normalizedPhase u (reflectWord d b)) (fun _ => 1) := by
  unfold Near
  simpa only [sub_self] using (phase_one a (f:=reflectWord d b)
    (fun u => reverse_edges u d hb)).sub_const 1

theorem path_limit (a : ℝ) (d : Cycle r) :
    Near (fun u : Scenario a => piece u (relation d false))
      (fun u => -(fixedTerm u.m:ℂ)*(u.x:ℂ)^r) := by
  have he := piece_path a (reflect_surj d false) (reflect_thin d false) (path_card d)
  rw [reflect_ker] at he
  refine he.trans ?_
  have hb : Bound (fun u : Scenario a => -(fixedTerm u.m:ℂ)) :=
    Bound.of_le 1 fun u => by unfold fixedTerm;split <;> simp
  simpa only [mul_one] using (reflected_limit a d (b:=false) (by simp)).mul_left
    (hb.mul ((Bound.of_le 1 fun u => u.x_norm).pow r))

theorem cycle_limit (a : ℝ) (d : Cycle r) (hr : 1 < r) :
    Near (fun u : Scenario a => piece u (relation d true))
      (fun u => (u.x:ℂ)^r) := by
  have he := piece_doubled a (reflect_surj d true) (reflect_thin d true) (reflect_card d)
  rw [reflect_ker] at he
  refine he.trans ?_
  simpa only [mul_one] using (reflected_limit a d (b:=true) (fun _ => hr)).mul_left
    ((Bound.of_le 1 fun u => u.x_norm).pow r)


end Bias

end ManovaMoments
