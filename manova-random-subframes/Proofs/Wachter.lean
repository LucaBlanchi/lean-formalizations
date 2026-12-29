module

public import Proofs.Semicircle
public import Proofs.Fixed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real Set MeasureTheory intervalIntegral

variable {γ p z t x : ℝ}

def arcMid (γ p : ℝ) := γ*(1-p)+p*(1-γ)
def radius (γ p : ℝ) := 2 * √(γ*(1-p)*p*(1-γ))
def bulk (γ p : ℝ) := Ioo (arcMid γ p-radius γ p) (arcMid γ p+radius γ p)
def weight (γ p x : ℝ) := arc (arcMid γ p) (radius γ p) x / (x*(1-x))
def sigmaLaw (γ p : ℝ) (f : ℝ → ℝ) :=
  (max (p-γ) 0*f 0 + max (p+γ-1) 0*f 1 +
    (∫ x in bulk γ p, weight γ p x * f x)/(2*π))/p

structure Interior (γ p : ℝ) : Prop where
  hg : 0 < γ
  hr : γ < 1
  hp : 0 < p
  hq : p < 1

namespace Interior
variable (h : Interior γ p)
include h

theorem r_pos : 0 < radius γ p := by
  obtain ⟨hg,hr,hp,hq⟩ := h
  have := sub_pos.mpr hr
  have := sub_pos.mpr hq
  unfold radius;positivity

theorem r_sq : (radius γ p)^2=4*(γ*(1-p)*p*(1-γ)) := by
  obtain ⟨hg,hr,hp,hq⟩ := h
  have := sub_pos.mpr hr
  have := sub_pos.mpr hq
  rw [radius,mul_pow,Real.sq_sqrt (by positivity)];ring

theorem left_sq : (p-γ)^2=(arcMid γ p)^2-(radius γ p)^2 := by rw [h.r_sq,arcMid];ring

theorem right_sq : (p+γ-1)^2=(1-arcMid γ p)^2-(radius γ p)^2 := by rw [h.r_sq,arcMid];ring

theorem edges : radius γ p ≤ arcMid γ p ∧ radius γ p ≤ 1-arcMid γ p := by
  have ha := mul_pos h.hg (sub_pos.mpr h.hq)
  have hb := mul_pos h.hp (sub_pos.mpr h.hr)
  have hc := mul_pos h.hg h.hp
  have hd := mul_pos (sub_pos.mpr h.hr) (sub_pos.mpr h.hq)
  have h1 : 0 < arcMid γ p := add_pos ha hb
  have h2 : 0 < 1-arcMid γ p := by unfold arcMid;linarith
  exact ⟨by nlinarith [h.left_sq,sq_nonneg (p-γ)],by nlinarith [h.right_sq,sq_nonneg (p+γ-1)]⟩

theorem bounds (hx : x∈bulk γ p) : 0 < x ∧ x < 1 :=
  ⟨by linarith [hx.1,h.edges.1],by linarith [hx.2,h.edges.2]⟩

theorem shift_eval (hz : 0 ≤ z) (ht : 0 ≤ t)
    (ht2 : t^2=(arcMid γ p+z)^2-(radius γ p)^2) :
    IntegrableOn (fun x => arc (arcMid γ p) (radius γ p) x/(x+z)) (bulk γ p) ∧
    (∫ x in bulk γ p, arc (arcMid γ p) (radius γ p) x/(x+z)) = π*(arcMid γ p+z-t) := by
  have hh := arc_integral h.r_pos (by linarith [h.edges.1] : radius γ p ≤ arcMid γ p+z) ht ht2
  have hl : arcMid γ p-radius γ p ≤ arcMid γ p+radius γ p := by linarith [h.r_pos]
  rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hl,integral_of_le hl,integral_Ioc_eq_integral_Ioo] at hh

theorem left_eval :
    IntegrableOn (fun x => arc (arcMid γ p) (radius γ p) x/x) (bulk γ p) ∧
    (∫ x in bulk γ p, arc (arcMid γ p) (radius γ p) x/x) = π*(arcMid γ p-|p-γ|) := by
  simpa only [add_zero] using h.shift_eval le_rfl (abs_nonneg (p-γ)) (by rw [sq_abs,add_zero,h.left_sq])

theorem right_eval :
    IntegrableOn (fun x => arc (arcMid γ p) (radius γ p) x/(1-x)) (bulk γ p) ∧
    (∫ x in bulk γ p, arc (arcMid γ p) (radius γ p) x/(1-x)) = π*(1-arcMid γ p-|p+γ-1|) := by
  let m := arcMid γ p
  let r := radius γ p
  have hh := arc_integral h.r_pos (by simpa using h.edges.2 : r ≤ (1-m)+0)
    (abs_nonneg (p+γ-1)) (by rw [sq_abs,add_zero];exact h.right_sq)
  have hl : m-r ≤ m+r := by have : 0 < r := h.r_pos;linarith
  have hi := (hh.1.comp_sub_left 1).symm
  have he := integral_comp_sub_left (a:=m-r) (b:=m+r) (fun x => arc (1-m) r x/(x+0)) 1
  rw [show 1-(m+r)=1-m-r by ring,show 1-(m-r)=1-m+r by ring,hh.2] at he
  rw [show 1-(1-m+r)=m-r by ring,show 1-(1-m-r)=m+r by ring] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hl] at hi
  rw [integral_of_le hl,integral_Ioc_eq_integral_Ioo] at he
  have ha (x : ℝ) : arc (1-m) r (1-x) = arc m r x := by
    rw [arc,arc,show 1-m-(1-x) = -(m-x) by ring,neg_sq]
  simpa only [ha,add_zero,r,m,bulk] using! And.intro hi he

theorem weight_eval :
    IntegrableOn (weight γ p) (bulk γ p) ∧
    (∫ x in bulk γ p, weight γ p x) = π*(1 - |p-γ| - |p+γ-1|) := by
  have he : EqOn (weight γ p)
      (fun x => arc (arcMid γ p) (radius γ p) x/x + arc (arcMid γ p) (radius γ p) x/(1-x))
      (bulk γ p) := by
    intro x hx
    obtain ⟨hl,hu⟩ := h.bounds hx
    have := sub_pos.mpr hu
    unfold weight
    field_simp;ring
  have hm : MeasurableSet (bulk γ p) := measurableSet_Ioo
  rw [integrableOn_congr_fun he hm,setIntegral_congr_fun hm he,integral_add h.left_eval.1 h.right_eval.1,
    h.left_eval.2,h.right_eval.2]
  exact ⟨h.left_eval.1.add h.right_eval.1,by ring⟩

omit h in
theorem max_abs (u : ℝ) : 2*max u 0 = u + |u| := by
  rcases le_total u 0 with ha|ha
  · rw [max_eq_right ha,abs_of_nonpos ha];ring
  rw [max_eq_left ha,abs_of_nonneg ha];ring

theorem sigma_one : sigmaLaw γ p (fun _ => 1)=1 := by
  simp only [sigmaLaw,mul_one,h.weight_eval.2]
  have hp := h.hp
  have := Real.pi_pos
  field_simp
  linarith [max_abs (p-γ),max_abs (p+γ-1)]

theorem sigma_resolvent (hz : 0 < z) (ht : 0 ≤ t)
    (ht2 : t^2=(arcMid γ p+z)^2-(radius γ p)^2) :
    2*p*(1+z)*sigmaLaw γ p (fun x => x/(x+z)) = p+γ+z-t := by
  have he : EqOn (fun x => weight γ p x*(x/(x+z)))
      (fun x => (arc (arcMid γ p) (radius γ p) x/(1-x) +
        arc (arcMid γ p) (radius γ p) x/(x+z))/(1+z)) (bulk γ p) := by
    intro x hx
    obtain ⟨hl,hu⟩ := h.bounds hx
    have := sub_pos.mpr hu
    unfold weight
    field_simp;ring
  have hm : MeasurableSet (bulk γ p) := measurableSet_Ioo
  have hs := h.shift_eval hz.le ht ht2
  rw [sigmaLaw,setIntegral_congr_fun hm he,MeasureTheory.integral_div,
    integral_add h.right_eval.1 hs.1,h.right_eval.2,hs.2,zero_div,mul_zero,zero_add]
  have hp := h.hp
  have := Real.pi_pos
  field_simp
  linarith [max_abs (p+γ-1)]

end Interior
end ManovaMoments
