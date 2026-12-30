module

public import Proofs.ConvexLawForms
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

def remainder (q : Bool) (k : ℕ) (t x : ℝ) :=
  x^k * (if q then k * kernel t x + (kernel t x)^2 else kernel t x)

theorem tail_step (q : Bool) (k : ℕ) (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    remainder q k 0 x - remainder q k t x = t * remainder q (k+1) t x := by
  cases q <;> simp [remainder,kernel,pow_succ] <;> field_simp <;> ring

theorem tail_global_step (q : Bool) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Set.EqOn (fun x => t⁻¹ * (remainder q k 0 x - remainder q k t x))
      (remainder q (k+1) t) (Set.Icc (0:ℝ) M) := by
  intro x hx
  dsimp only
  rw [tail_step q k t x ht.le hx.1,inv_mul_cancel_left₀ ht.ne']

theorem tail_cont (q : Bool) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (remainder q k t) (Set.Icc (0:ℝ) M) := by
  have hh (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) M) : 1 + t*x ≠ 0 := by
    have := hx.1
    positivity
  cases q <;> unfold remainder kernel <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    fun_prop (disch := exact hh _ (by assumption))

theorem tail_small (q : Bool) (k : ℕ) (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ Set.Icc (0:ℝ) M,
      |remainder q k 0 x - remainder q k t x| ≤ ε := by
  let C := M^(k+1)*(k+2:ℝ)+1
  have hc : 0 < C := by unfold C; positivity
  let t := ε/C
  have ht : 0 < t := by unfold t;positivity
  refine ⟨t,ht,fun x hx => ?_⟩
  have hh : 0 ≤ kernel t x := by have := hx.1;unfold kernel;positivity
  have hh' : kernel t x ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hx.1])
  have hu : |remainder q (k+1) t x| ≤ C := by
    have hk : 0 ≤ (k:ℝ) := by positivity
    have hx0 := hx.1
    unfold remainder C
    rw [abs_mul,abs_pow,abs_of_nonneg hx0]
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply mul_le_mul (pow_le_pow_left₀ hx.1 hx.2 _) _ (abs_nonneg _) (by positivity)
    split
    · rw [abs_of_nonneg (by positivity),Nat.cast_add,Nat.cast_one]
      nlinarith
    rw [abs_of_nonneg hh]
    linarith
  rw [tail_step q k t x ht.le hx.1,abs_mul,abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left hu ht.le).trans_eq (div_mul_cancel₀ _ hc.ne')

end ConvexLaw

end ManovaMoments
