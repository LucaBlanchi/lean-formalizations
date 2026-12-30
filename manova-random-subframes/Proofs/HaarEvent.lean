module

public import Proofs.HaarAverage
public import Proofs.HaarPayment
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

variable {g : ℝ}

def fail (A B : Submodule ℝ E) (u : E) (L g : ℝ) :=
  {T : Rot E | ∃ x ∈ A, ∃ y ∈ B, L*(‖x‖^2+(g-1)*⟪u,x⟫^2+‖y‖^2) < 2*⟪act T x,y⟫}

theorem fail_meas (A B : Submodule ℝ E) (u : E) (L g : ℝ) :
    MeasurableSet (fail A B u L g) := by
  apply IsOpen.measurableSet
  rw [isOpen_iff_forall_mem_open]
  rintro T ⟨x,hx,y,hy,he⟩
  refine ⟨{T | L*(‖x‖^2+(g-1)*⟪u,x⟫^2+‖y‖^2) < 2*⟪act T x,y⟫},?_,?_,he⟩
  · exact fun _ hh => ⟨x,hx,y,hy,hh⟩
  exact isOpen_lt continuous_const
    (continuous_const.mul ((continuous_act x).inner continuous_const))

theorem fail_source (hL : 0 < L) (B : Submodule ℝ E) (u : E) (g : ℝ) :
    fail ⊥ B u L g = ∅ := by
  ext T
  simp [fail,act,not_lt,hL.le,mul_nonneg]

theorem fail_target (hL : 0 < L) (hg : 0 < g) (hu : ‖u‖=1) (A : Submodule ℝ E) :
    fail A ⊥ u L g = ∅ := by
  ext T
  simp only [fail,Set.mem_ofPred,Submodule.mem_bot,exists_eq_left,inner_zero_right,
    mul_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
    Set.notMem_empty,iff_false,not_exists,not_and,not_lt]
  intro x _
  refine mul_nonneg hL.le ?_
  have hh := abs_real_inner_le_norm u x
  rw [hu,one_mul] at hh
  have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at ht
  linarith [mul_nonneg hg.le (sq_nonneg ⟪u,x⟫)]

theorem mass_empty : mass (∅ : Set (Rot E)) = 0 := by simp [mass,weight]

end Haar

end ManovaMoments
