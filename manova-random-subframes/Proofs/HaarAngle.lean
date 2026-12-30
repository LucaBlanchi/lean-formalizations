module

public import Proofs.HaarIteration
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

def overflow (A B : Submodule ℝ E) (t : ℝ) :=
  {T : Rot E | ∃ x ∈ A, t*‖x‖^2 < energy B (act T x)}

theorem overflow_meas (A B : Submodule ℝ E) (t : ℝ) :
    MeasurableSet (overflow A B t) := by
  apply IsOpen.measurableSet
  rw [isOpen_iff_forall_mem_open]
  rintro T ⟨x,hx,he⟩
  refine ⟨{T | t*‖x‖^2 < energy B (act T x)},?_,isOpen_lt continuous_const (energy_cont B x),he⟩
  exact fun _ hh => ⟨x,hx,hh⟩

theorem overflow_fail (hL : 0 < L) (u : E) (hg : a ≤ 1) (ht : L^2 ≤ t) :
    overflow A B t ⊆ fail A B u L a := by
  rintro T ⟨x,hx,h⟩
  let y := B.starProjection (act T x)
  have hy : y ∈ B := (B.orthogonalProjectionOnto _).2
  have hh : ⟪act T x,y⟫ = ‖y‖^2 := by
    rw [real_inner_comm,←projected_inner hy,real_inner_self_eq_norm_sq]
  refine ⟨x,hx,L⁻¹ • y,B.smul_mem _ hy,?_⟩
  rw [real_inner_smul_right,hh,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have he : L^2*‖x‖^2 < ‖y‖^2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) h
  field_simp
  linarith only [he,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg)
    (mul_nonneg (sq_nonneg L) (sq_nonneg ⟪u,x⟫))]

theorem angle {G R : ℝ} {l : ℕ} (s : Setup G R L η) (ht : L^2 ≤ t)
    (hp : margin G R η l (finrank ℝ B) (finrank ℝ A) (finrank ℝ E)) :
    mass (overflow A B t) ≤ 2*finrank ℝ A*(1-η)^l := by
  by_cases ha : A=⊥
  · have hh : overflow A B t = ∅ := by simp [overflow,ha,act,energy]
    rw [hh,mass_empty]
    have := sub_pos.mpr s.small
    positivity
  obtain ⟨u,hu,hu',_⟩ := aligned ha (A.zero_mem)
  refine (mass_mono (overflow_meas ..) (fail_meas ..) (overflow_fail s.low u s.weight.2 ht)).trans ?_
  exact iterate s _ hu' hu le_rfl hp


end Haar

end ManovaMoments
