module

public import Proofs.LayerDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two discounted rotation inequalities in an unnormalized basis. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {m t u z : ℝ}


def cost (u m t a c : ℝ) := m*a^2+(1-u^2)*t*c^2

structure Param (u z m t : ℝ) : Prop where
  up : 0 < u
  ul : u < 1
  zp : 0 < z
  mp : 0 < m
  low : z^2*t ≤ m
  mt : m ≤ t
  tl : t ≤ 1
  eq : m*(1+u*z*t) = z*(u+z*t)

theorem data {b j : ℕ} (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) :
    Param (ratio b (j+1)) z (responseAt b z (j+1)) (responseAt b z j) := by
  refine ⟨ratio_pos hb,ratio_lt hb,hz,(response_bounds hb hz hz').1,response_low hb hz hz',
    response_step hb hz hz', (response_bounds hb hz hz').2.trans hz',?_⟩
  have hh := ratio_pos (j:=j+1) hb
  have ht := (response_bounds (j:=j) hb hz hz').1
  rw [responseAt,step,div_mul_cancel₀ _ (by positivity)]

theorem Param.v (p : Param u z m t) : 0 < 1-u^2 := sub_pos.mpr (pow_lt_one₀ p.up.le p.ul (by decide))
theorem Param.tp (p : Param u z m t) : 0 < t := p.mp.trans_le p.mt

theorem residual (p : Param u z m t) : 0 ≤ t⁻¹ - z^2*((1-u^2)*m⁻¹+u^2*t) := by
  have ht := p.tp
  have hm := p.mp
  have h : t ≤ m⁻¹ := by
    exact p.tl.trans ((one_le_inv₀ hm).mpr (p.mt.trans p.tl))
  have ha := mul_le_mul_of_nonneg_left h (sq_nonneg u)
  have he : z^2*m⁻¹ ≤ t⁻¹ := by
    rw [←div_eq_mul_inv,div_le_iff₀ hm,inv_mul_eq_div,le_div_iff₀ ht]
    exact p.low
  exact sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left
    (by linarith only [ha] : (1-u^2)*m⁻¹ + u^2*t ≤ m⁻¹) (sq_nonneg z)) he)

theorem rotate_low (p : Param u z m t) (a c : ℝ) :
    z^2 * cost u m⁻¹ t (u*a+(1-u^2)*c) (a-u*c) ≤ cost u m t⁻¹ a c := by
  have hu := p.up
  have hz := p.zp
  have ht := p.tp
  have hm := p.mp
  obtain ⟨e,rfl⟩ : ∃ e, a=(1+u*z*t)*e :=
    ⟨a/(1+u*z*t), by field_simp⟩
  obtain ⟨f,rfl⟩ : ∃ f, c=z*t*e+f := ⟨c-z*t*e, by ring⟩
  rw [show u*((1+u*z*t)*e)+(1-u^2)*(z*t*e+f)=(u+z*t)*e+(1-u^2)*f by ring,
      show (1+u*z*t)*e-u*(z*t*e+f)=e-u*f by ring]
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg p.v.le (residual p)) (sq_nonneg f) using 1
  unfold cost
  field_simp
  linear_combination
    t*e*((m*(1+u*z*t)+z*(u+z*t))*e + 2*z*(1-u^2)*f) * p.eq

theorem rotate_high (p : Param u z m t) (a c : ℝ) :
    z^2 * cost u m t⁻¹ (u*a+(1-u^2)*c) (a-u*c) ≤ cost u m⁻¹ t a c := by
  let v := 1-u^2
  have hv : 0 < v := p.v
  have ht := p.tp
  have hm := p.mp
  have h := rotate_low p (v*c) (-a)
  rw [show u*(v*c)+(1-u^2)*(-a) = -(v*(a-u*c)) by unfold v;ring,
    show v*c-u*(-a) = u*a+(1-u^2)*c by unfold v;ring] at h
  have hh : cost u m t⁻¹ (u*a+(1-u^2)*c) (a-u*c) * v ≤
      cost u m⁻¹ t (-(v*(a-u*c))) (u*a+(1-u^2)*c) := by
    have h₁ := mul_le_mul_of_nonneg_right p.mt (mul_nonneg hv.le (sq_nonneg (u*a+v*c)))
    have h₂ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm p.mt)
      (mul_nonneg (sq_nonneg v) (sq_nonneg (a-u*c)))
    rw [one_div,one_div] at h₂
    unfold cost;unfold v at *
    linarith only [h₁,h₂]
  apply le_of_mul_le_mul_right _ hv
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans (h.trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right p.mt (mul_nonneg (sq_nonneg v) (sq_nonneg c))
  have h₂ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm p.mt)
      (mul_nonneg hv.le (sq_nonneg a))
  rw [one_div,one_div] at h₂
  unfold cost;unfold v at *
  linarith only [h₁,h₂]

end DirectProduct.Layers
