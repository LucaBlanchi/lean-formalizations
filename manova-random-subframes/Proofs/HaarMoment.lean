module

public import Proofs.HaarInvariant
public import Proofs.HaarSum
public import Proofs.HaarAverage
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

def moment (A : Submodule ℝ E) (x : E) (n : ℕ) :=
  ∫ T, energy A (act T x)^n ∂law E

theorem moment_step (A : Submodule ℝ E) (hx : ‖x‖=1) (n : ℕ) :
    ((finrank ℝ E:ℝ)+2*n)*moment A x (n+1) =
      ((finrank ℝ A:ℝ)+2*n)*moment A x n := by
  let f (i j) (T : Rot E) := slope n ⟪frame A i,act T x⟫ ⟪frame Aᗮ j,act T x⟫
    (energy A (act T x)) 0
  have hc (i j) : Continuous (f i j) := by
    have := continuous_act x
    have := energy_cont A x
    unfold f slope Z Z' X Y X' Y' dx dd;fun_prop
  have he (i j) : (∫ T, f i j T ∂law E) = 0 :=
    invariant (frame_mem A i) (frame_mem Aᗮ j) (frame_unit A i) (frame_unit Aᗮ j) n x
  have hh : (∫ T, ∑ i, ∑ j, f i j T ∂law E) = 0 := by
    rw [integral_finsetSum]
    · refine sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum]
      · simp [he]
      exact fun _ _ => integrable (hc ..)
    exact fun i _ => integrable (continuous_finsetSum _ fun _ _ => hc ..)
  have hn (T : Rot E) : ‖act T x‖=1 := (norm_act T x).trans hx
  unfold f at hh
  simp_rw [slope_sum A n (hn _)] at hh
  rw [integral_sub,integral_const_mul,integral_const_mul] at hh
  · unfold moment;linarith
  all_goals exact integrable (continuous_const.mul ((energy_cont A x).pow _))

theorem moment_bound (A : Submodule ℝ E) (hx : ‖x‖=1) {l : ℕ}
    (hn : 0 < (finrank ℝ E:ℝ)) (hd : 0 < d) (hd' : d ≤ 1) (hη : 0 ≤ η) (he : η < 1)
    (h : (finrank ℝ A:ℝ)+2*l ≤ (d-η)*finrank ℝ E) :
    moment A x l ≤ ((1-η)*d)^l := by
  have he' := sub_pos.mpr he
  induction l with
  | zero => simp [moment]
  | succ l ih =>
    push_cast at h
    have ht := ih (by linarith)
    have hb : (finrank ℝ A:ℝ)+2*l ≤ ((finrank ℝ E:ℝ)+2*l)*((1-η)*d) := by
      have hw : (d-η) ≤ (1-η)*d := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hw hn.le,
        mul_nonneg (by positivity : 0 ≤ 2*(l:ℝ)) (mul_pos he' hd).le]
    apply le_of_mul_le_mul_left _ (show 0<(finrank ℝ E:ℝ)+2*l by positivity)
    rw [moment_step A hx]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (by ring))

end Haar

end ManovaMoments
