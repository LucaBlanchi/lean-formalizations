module

public import Proofs.OperatorStack
public import Proofs.OperatorCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

theorem Midpoint.jensen_stack (hf : Midpoint f) (t : J → ℝ) (U : J → Matrix ι ι ℝ)
    (ht : ∀ i, 0 ≤ t i) (h1 : ∑ i, (U i)ᴴ * U i = 1)
    (hd : ∑ i, t i • ((U i)ᴴ * U i) = diagonal x) :
    ∑ i, f (x i) ≤ ∑ j, f (t j)*total ((U j)ᴴ * U j) := by
  have he : (stack U)ᴴ * stack U = 1 := (stack_square U).trans h1
  have hd' : (stack U)ᴴ * diagonal (fun z : J × ι => t z.1) * stack U = diagonal x := by
    rw [stack_weighted U t,hd]
  have hh := total_nonneg (Midpoint.compress (ι:=J × ι) (J:=ι) (V:=stack U) (x:=fun z : J × ι => t z.1)
    (y:=x) hf (fun z => ht z.1) he hd')
  have hw : (stack U)ᴴ * diagonal (f ∘ fun z : J × ι => t z.1) * stack U =
      ∑ j, f (t j) • ((U j)ᴴ * U j) := stack_weighted U (fun j => f (t j))
  have hu' (A B : Matrix ι ι ℝ) : total (A-B) = total A - total B := by
    simp [total,sum_sub_distrib]
  rw [hw,hu',total_sum,sub_nonneg] at hh
  have hv : total (diagonal (f ∘ x)) = ∑ i, f (x i) := by simp [total,Matrix.diagonal_apply]
  rwa [hv] at hh

theorem Midpoint.jensen (hf : Midpoint f) {c : ℝ} (h : Packet f 1 (diagonal x) c) :
    ∑ i, f (x i) ≤ c := by
  classical
  obtain ⟨J,_,t,W,ht,hw,h1,hd,rfl⟩ := h
  choose U hu using fun i => square_factor (hw i)
  simp_rw [hu] at h1 hd ⊢
  exact hf.jensen_stack t U ht h1 hd

theorem Midpoint.rescale (hf : Midpoint f) {c r : ℝ} (hr : 0 ≤ r)
    (h : Packet f (r • 1) (r • diagonal x) (c+r*(∑ i, f (x i)))) : 0 ≤ c := by
  rcases hr.eq_or_lt with he|hr
  · subst r
    simp only [zero_smul,zero_mul,add_zero] at h
    obtain ⟨J,_,t,W,ht,hw,h1,_,rfl⟩ := h
    have hh := total_sum W (fun _ => 1)
    simp [h1,show total (0:Matrix ι ι ℝ)=0 by simp [total]] at hh
    have he (j) := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun i => total (W i))
      (fun i _ => total_nonneg (hw i))).mp hh.symm j (mem_univ _)
    simp [he]
  have hh := h.smul (inv_nonneg.mpr hr.le)
  rw [inv_smul_smul₀ hr.ne',inv_smul_smul₀ hr.ne'] at hh
  have ht := hf.jensen hh
  rw [←div_eq_inv_mul,le_div_iff₀ hr] at ht
  linarith

end Operator

end ManovaMoments
