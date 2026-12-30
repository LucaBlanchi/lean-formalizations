module

public import Proofs.ConvexLawBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

theorem perturb (ha : A.PosSemidef) (hb : B.PosSemidef) (hr : 0 ≤ ρ)
    (ht : B = A + (t:ℂ) • Z) :
    R B ρ = R A ρ - ((ρ*t:ℝ):ℂ) • (R A ρ*Z*R B ρ) := by
  have ha' := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef (ha.smul (by exact_mod_cast hr : (0:ℂ) ≤ ρ))).isUnit)
  have hb' := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef (hb.smul (by exact_mod_cast hr : (0:ℂ) ≤ ρ))).isUnit)
  have he := congrArg (fun X => R A ρ * X) hb'
  conv_lhs at he => rhs; lhs; rhs; arg 2; rw [ht]
  rw [smul_add,smul_smul,←Complex.ofReal_mul,←add_assoc,Matrix.add_mul,Matrix.mul_add,
    ←Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,←Matrix.mul_assoc _ Z,
    Matrix.mul_one] at he
  unfold R at he
  rw [ha',Matrix.one_mul] at he
  exact eq_sub_of_add_eq he

theorem expansion (ha : A.PosSemidef) (hb : B.PosSemidef) (hr : 0 ≤ ρ)
    (ht : B = A + (t:ℂ) • Z) :
    rt (R B ρ) = rt (R A ρ) - ρ*t*rt (spec ha (fun x => kernel ρ x^2)*Z) +
      (ρ*t)^2*rt ((R A ρ*Z)*(R A ρ*Z)*R B ρ) := by
  have he := perturb ha hb hr ht
  conv_lhs => rw [he,he]
  rw [Matrix.mul_sub,Matrix.mul_smul,←Matrix.mul_assoc (R A ρ*Z) (R A ρ*Z),
    rt_sub,rt_smul,rt_sub,rt_smul]
  have hh : rt (R A ρ*Z*R A ρ) = rt (spec ha (fun x => kernel ρ x^2)*Z) := by
    have hs : spec ha (fun x => kernel ρ x^2) = R A ρ*R A ρ := by
      simp only [kernel,sq,R,←spec_resolvent ha hr,spec_mul]
    rw [rt,trace_mul_cycle,hs]
    rfl
  rw [hh]
  ring

theorem quadratic [Nonempty ι] (ha : A.PosSemidef) (hb : B.PosSemidef) (hr : 0 ≤ ρ)
    (ht : B = A + (t:ℂ) • Z) (hz : ‖Z‖ ≤ K) :
    rt (R B ρ) ≤ rt (R A ρ) - ρ*t*rt (spec ha (fun x => kernel ρ x^2)*Z) +
      (ρ*t)^2*(Fintype.card ι * K^2) := by
  rw [expansion ha hb hr ht]
  gcongr
  refine (le_abs_self _).trans ((rt_bound _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hk := (norm_nonneg _).trans hz
  have hz' := (norm_mul_le (R A ρ) Z).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (contraction ha hr)).trans hz)
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (contraction hb hr)).trans
    ((norm_mul_le ..).trans (by rw [sq];gcongr)))

end ConvexLaw

end ManovaMoments
