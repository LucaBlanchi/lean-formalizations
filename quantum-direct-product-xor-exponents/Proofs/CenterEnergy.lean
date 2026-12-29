module

public import Proofs.LayerDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Centered quadratic energies average exactly over unordered exchanges. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {X I : Type} (P : MetricForm X) {S : Finset I} {d : I → Vec X}


theorem scale (a : ℝ) (v : Vec X) : P (ray (a • v)) = a^2 * P (ray v) := by
  rw [← smul_eq_mul,←map_smul]
  congr 1;ext;simp [ray];ring

@[simp] theorem ray_zeroE : ray (0:Vec X) = 0 := by ext;simp [ray]

theorem center_sum (hd : ∑ i ∈ S, d i = 0) (v : Vec X) :
    ∑ i ∈ S, P (ray (v+d i)) = #S * P (ray v) + ∑ i ∈ S, P (ray (d i)) := by
  rw [←map_sum,←map_sum,←smul_eq_mul,←map_smul,←map_add]
  congr 1;ext x y
  have he (z) : ∑ i ∈ S, d i z = 0 := by rw [← Finset.sum_apply,hd];rfl
  simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ray,mul_add,add_mul,
    sum_add_distrib,←mul_sum,←sum_mul,he,sum_const,nsmul_eq_mul]
  ring

theorem center_diff (hd : ∑ i ∈ S, d i = 0) :
    ∑ i ∈ S, ∑ j ∈ S, P (ray (d i-d j)) =
      (2*#S) * ∑ i ∈ S, P (ray (d i)) := by
  have e (i : I) : ∑ j ∈ S, P (ray (d i-d j)) =
      #S * P (ray (d i)) + ∑ j ∈ S, P (ray (d j)) := by
    have hh := center_sum P (d:=fun j => -d j) (by rw [sum_neg_distrib,hd,neg_zero]) (d i)
    have h (v : Vec X) : ray (-v) = ray v := by ext;simp [ray]
    simpa only [sub_eq_add_neg,h] using hh
  simp only [e,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  ring

theorem center_scaled (hd : ∑ i ∈ S, d i = 0) (u v : ℝ) (g : Vec X) :
    ∑ i ∈ S, P (ray (u • g + v • d i)) =
    #S * (u^2 * P (ray g)) + v^2 * ∑ i ∈ S, P (ray (d i)) := by
  rw [center_sum P (d:=fun i => v • d i) (by rw [←smul_sum,hd,smul_zero])]
  simp only [scale,←mul_sum]

end DirectProduct.Layers
