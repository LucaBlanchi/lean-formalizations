module

public import Proofs.BiasObserved
public import Proofs.Fixed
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

variable {m : Option ℕ}

def realAvg (m : Option ℕ) (p : ℝ) (f : Bits ι → ℝ) :=
  match m with
  | none => E p f
  | some k => ave (fun S => f (bitsOf S)) k

theorem realAvg_add (f g : Bits ι → ℝ) :
    realAvg m p (fun b => f b + g b) = realAvg m p f + realAvg m p g := by
  cases m with
  | none => exact E_add ..
  | some k => simp only [realAvg,ave,sum_add_distrib,add_div]

theorem realAvg_sub (f g : Bits ι → ℝ) :
    realAvg m p (fun b => f b - g b) = realAvg m p f - realAvg m p g := by
  cases m with
  | none => exact E_sub ..
  | some k => exact ave_sub ..

theorem realAvg_mul (a : ℝ) (f : Bits ι → ℝ) :
    realAvg m p (fun b => a*f b) = a*realAvg m p f := by
  cases m with
  | none => exact E_mul ..
  | some k => exact ave_mul ..

theorem realAvg_re (f : Bits ι → ℂ) :
    realAvg m p (fun b => (f b).re) = (avg m p f).re := by
  cases m with
  | none => simp [realAvg,E,avg,mean,Complex.re_sum,Complex.mul_re]
  | some k =>
    have he (r : ℝ) : r⁻¹ = r*(r⁻¹*r⁻¹) := by
      by_cases hr : r=0
      · simp [hr]
      field_simp
    simp [realAvg,ave,avg,layerMean,div_eq_mul_inv,Complex.re_sum,Complex.mul_re]
    exact Or.inl (he _)

theorem realAvg_diff (f : ℝ → Bits ι → ℝ) (g : Bits ι → ℝ)
    (h : ∀ b, HasDerivAt (fun s => f s b) (g b) t) :
    HasDerivAt (fun s => realAvg m p (f s)) (realAvg m p g) t := by
  cases m with
  | none => exact HasDerivAt.fun_sum (u:=univ) fun b _ => (h b).const_mul _
  | some k =>
    exact (HasDerivAt.fun_sum (u:=layer ι k) fun S _ => h (bitsOf S)).div_const _

omit [DecidableEq ι] in
theorem admitted {k : ℕ} (hm : admissible (Fintype.card ι) p (some k))
    (hq : p ≤ 1) : k ≤ Fintype.card ι := by
  have he := hm k rfl
  have : (k:ℝ) ≤ Fintype.card ι := he ▸ mul_le_of_le_one_right (Nat.cast_nonneg _) hq
  exact_mod_cast this

theorem realAvg_const (hm : admissible (Fintype.card ι) p m) (hq : p ≤ 1) (a : ℝ) :
    realAvg m p (fun _ : Bits ι => a) = a := by
  cases m with
  | none => exact E_const ..
  | some k =>
    have h := layer_pos (admitted hm hq)
    simp only [realAvg,ave,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ h.ne']

theorem realAvg_pop (hm : admissible (Fintype.card ι) p m) (hq : p ≤ 1) :
    realAvg m p (@pop ι _) = Fintype.card ι * p := by
  cases m with
  | none => exact E_pop ..
  | some k =>
    rw [hm k rfl,←realAvg_const hm hq (k:ℝ)]
    apply ave_congr
    intro S hS
    rw [pop,show support (bitsOf S) = S from (subsets ι).right_inv S,hS]

theorem rt_pop (b : Bits ι) : rt (mask 0 b) = pop b := by
  rw [rt,mask,trace_diagonal,Complex.re_sum,pop_sum]
  exact sum_congr rfl fun i _ => by cases b i <;> simp [bit]


end Bias

end ManovaMoments
