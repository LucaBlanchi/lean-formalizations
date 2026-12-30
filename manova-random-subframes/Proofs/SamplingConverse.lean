module

public import Proofs.SamplingEmpty
public import Proofs.SamplingBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

omit [DecidableEq κ] in
theorem center_uniform (F : Matrix κ ι ℂ) (b : Bits ι) (a : ℝ)
    (hf : ∀ x, 0 ≤ x → |f x| ≤ K) :
    |center F f (f 0) a b| ≤ (2*K+|f 0-a|) * Fintype.card ι := by
  have hh : |sampleTest F f b| ≤ Fintype.card ι*K := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    exact (sum_le_sum (s:=univ) (fun i _ =>
      hf _ ((subgram_psd F b).eigenvalues_nonneg i))).trans (by simp)
  have he := (abs_sub (sampleTest F f b) (Fintype.card ι*f 0)).trans
    (add_le_add hh (show |(Fintype.card ι:ℝ)*f 0| ≤ Fintype.card ι*K by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hf 0 le_rfl) (by positivity)))
  rw [center]
  apply (abs_add_le ..).trans
  rw [abs_mul (pop b),abs_of_nonneg (pop_range b).1]
  linarith only [he,mul_le_mul_of_nonneg_right (pop_range b).2 (abs_nonneg (f 0-a))]

omit [DecidableEq κ] in
theorem average_bound [Nonempty ι] (hv : Valid (Fintype.card ι) p m)
    (F : Matrix κ ι ℂ) (a : ℝ) (hf : ∀ x, 0 ≤ x → |f x| ≤ K) (hε : 0 < ε) :
    |obs p m F f - ((1-p)*f 0+p*a)| ≤
      ε + (2*K+|f 0-a|) * chance p m (deviationEvent F f a ε) := by
  let c := 2*K+|f 0-a|
  let A := deviationEvent F f a ε
  let Y := fun b => Fintype.card ι*ε + (c*Fintype.card ι)*A.indicator (fun _ => 1) b
  have hh (b : Bits ι) : |center F f (f 0) a b| ≤ Y b := by
    by_cases h : b∈A
    · unfold Y
      rw [Set.indicator_of_mem h,mul_one]
      exact (center_uniform F b a hf).trans (le_add_of_nonneg_left (by positivity))
    have h' : |empirical F f b - a| < ε := not_le.mp h
    unfold Y
    rw [Set.indicator_of_notMem h,mul_zero,add_zero,center_formula,abs_mul,abs_of_nonneg
      (pop_range b).1,mul_comm (Fintype.card ι:ℝ)]
    exact mul_le_mul h'.le (pop_range b).2 (pop_range b).1 hε.le
  have h1 := hv.mono (X:=fun b => -1*Y b) (Y:=center F f (f 0) a) (fun b =>
    by rw [neg_one_mul]; exact (abs_le.mp (hh b)).1)
  have h2 := hv.mono (X:=center F f (f 0) a) (Y:=Y) (fun b => (abs_le.mp (hh b)).2)
  rw [ConvexLaw.mean_mul,neg_one_mul] at h1
  have he : |meanN p m (center F f (f 0) a)| ≤ meanN p m Y := abs_le.mpr ⟨h1,h2⟩
  unfold Y at he
  rw [mean_center hv,ConvexLaw.mean_add,ConvexLaw.mean_mul _ _ (c*Fintype.card ι),hv.const,
    mul_div_cancel_left₀ _ (show (Fintype.card ι:ℝ) ≠ 0 by positivity),mul_assoc] at he
  exact he

end Sampling

end ManovaMoments
