module

public import Proofs.HaarMotion
public import Proofs.HaarDerivative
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

theorem energy_cont (A : Submodule ℝ E) (x : E) :
    Continuous (fun T : Rot E => energy A (act T x)) :=
  (A.starProjection.continuous.comp (continuous_act x)).norm.pow _

theorem invariant (ha : u ∈ A) (hb : v ∈ Aᗮ) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (n : ℕ) (x : E) :
    (∫ T, slope n ⟪u,act T x⟫ ⟪v,act T x⟫ (energy A (act T x)) 0 ∂law E) = 0 := by
  let f (t : ℝ) (T : Rot E) := poly n ⟪u,act T x⟫ ⟪v,act T x⟫ (energy A (act T x)) t
  let g (t : ℝ) (T : Rot E) := slope n ⟪u,act T x⟫ ⟪v,act T x⟫ (energy A (act T x)) t
  have hc := continuous_act x
  have he := energy_cont A x
  refine invariant_derivative f g ?_ ?_ (fun _ _ => poly_deriv ..) ?_
  · intro t; unfold f poly Z X Y dx;fun_prop
  · have hc' : Continuous (fun z : ℝ × Rot E => act z.2 x) := hc.comp continuous_snd
    have he' : Continuous (fun z : ℝ × Rot E => energy A (act z.2 x)) := he.comp continuous_snd
    unfold Function.uncurry g slope Z' Z X' Y' X Y dd dx;fun_prop
  let H (T : Rot E) := energy A (act T x)^n * ⟪u,act T x⟫ * ⟪v,act T x⟫
  have hh (t) : (∫ T, f t T ∂law E) = ∫ T, H T ∂law E := by
    refine Eq.trans ?_ (integral_mul_left_eq_self H (reflect u v t))
    simp only [H,f,act_mul,reflected ha hb hu hv]
  intro t;rw [hh,hh]

end Haar

end ManovaMoments
