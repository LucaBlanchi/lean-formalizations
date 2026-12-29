module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real Set MeasureTheory intervalIntegral

variable {m r x z : ℝ}

def arc (m r x : ℝ) := Real.sqrt (r^2-(m-x)^2)
def arcAngle (m r x : ℝ) := Real.arccos ((m-x)/r)
def twist (m r z x : ℝ) := ((m+z)*(m-x)-r^2)/(r*(x+z))

theorem arc_pos (hx : x ∈ Ioo (m-r) (m+r)) : 0 < arc m r x := by
  apply Real.sqrt_pos_of_pos
  nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]

theorem arc_sq (hx : x ∈ Ioo (m-r) (m+r)) : (arc m r x)^2 = r^2-(m-x)^2 := by
  exact Real.sq_sqrt (Real.sqrt_pos.mp (arc_pos hx)).le

theorem arc_deriv (hx : x ∈ Ioo (m-r) (m+r)) :
    HasDerivAt (arc m r) ((m-x)/arc m r x) x := by
  have he := ((((hasDerivAt_id' x).const_sub m).pow 2).const_sub (r^2)).sqrt
    (Real.sqrt_pos.mp (arc_pos hx)).ne'
  unfold arc;convert he using 1;simp only [Pi.pow_apply];ring

theorem acos_deriv {f : ℝ → ℝ} {a s : ℝ}
    (h : HasDerivAt f a x) (hs : 0 < s) (he : 1 - (f x)^2 = s^2) :
    HasDerivAt (fun y => arccos (f y)) (-(1/s)*a) x := by
  have h1 : f x ≠ -1 := by intro hf;rw [hf] at he;nlinarith
  have h2 : f x ≠ 1 := by intro hf;rw [hf] at he;nlinarith
  have ht := (Real.hasDerivAt_arccos h1 h2).comp x h
  rw [he,Real.sqrt_sq hs.le] at ht
  exact ht

theorem arcAngle_deriv (hr : 0 < r) (hx : x ∈ Ioo (m-r) (m+r)) :
    HasDerivAt (arcAngle m r) (1/arc m r x) x := by
  have hw := arc_pos hx
  have hh := acos_deriv (((hasDerivAt_id' x).const_sub m).div_const r) (div_pos hw hr)
    (by rw [div_pow,div_pow,arc_sq hx];field_simp)
  convert hh using 1 <;> try rfl
  field_simp

theorem twist_deriv {t : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (m-r) (m+r))
    (hz : r ≤ m+z) (ht : 0 < t) (ht2 : t^2=(m+z)^2-r^2) :
    HasDerivAt (fun y => arccos (twist m r z y)) (t/((x+z)*arc m r x)) x := by
  have hw := arc_pos hx
  have hd : 0 < x+z := by linarith [hx.1]
  have h := (((((hasDerivAt_id' x).const_sub m).const_mul (m+z)).sub_const (r^2)).div
    (((hasDerivAt_id' x).add_const z).const_mul r) (mul_pos hr hd).ne')
  have hh := acos_deriv h (div_pos (mul_pos ht hw) (mul_pos hr hd))
    (by simp only [Pi.div_apply,div_pow,mul_pow,ht2,arc_sq hx];field_simp;ring)
  convert hh using 1 <;> try rfl
  field_simp
  linear_combination ht2

def primitiveArc (m r z t x : ℝ) :=
  arc m r x + (m+z)*arcAngle m r x - t*arccos (twist m r z x)

theorem primitive_deriv {t : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (m-r) (m+r))
    (hz : r ≤ m+z) (ht : 0 ≤ t) (ht2 : t^2=(m+z)^2-r^2) :
    HasDerivAt (primitiveArc m r z t) (arc m r x/(x+z)) x := by
  have hw := arc_pos hx
  have hd : 0 < x+z := by linarith [hx.1]
  have hv : HasDerivAt (fun y => t * arccos (twist m r z y)) (t*(t/((x+z)*arc m r x))) x := by
    rcases ht.eq_or_lt with h|h
    · subst t;simp;exact hasDerivAt_const _ _
    exact (twist_deriv hr hx hz h ht2).const_mul t
  convert ((arc_deriv hx).add ((arcAngle_deriv hr hx).const_mul (m+z))).sub hv using 1 <;> try rfl
  field_simp
  linear_combination arc_sq hx + ht2

theorem primitive_cont {t : ℝ} (hr : 0 < r)
    (hz : r ≤ m+z) (ht : 0 ≤ t) (ht2 : t^2=(m+z)^2-r^2) :
    ContinuousOn (primitiveArc m r z t) (Icc (m-r) (m+r)) := by
  have h : Continuous (fun x => arc m r x + (m+z)*arcAngle m r x) := by
    unfold arc arcAngle;fun_prop
  refine h.continuousOn.sub ?_
  rcases ht.eq_or_lt with h0|h0
  · subst t;simp;exact continuousOn_const
  have ha : r < m+z := by nlinarith
  have hd : ∀ x ∈ Icc (m-r) (m+r), r*(x+z) ≠ 0 :=
    fun x hx => (mul_pos hr (show 0 < x+z by linarith [hx.1])).ne'
  simp only [twist];fun_prop (disch:=assumption)

theorem arc_integral {t : ℝ} (hr : 0 < r)
    (hz : r ≤ m+z) (ht : 0 ≤ t) (ht2 : t^2=(m+z)^2-r^2) :
    IntervalIntegrable (fun x => arc m r x/(x+z)) volume (m-r) (m+r) ∧
    (∫ x in m-r..m+r, arc m r x/(x+z)) = π*(m+z-t) := by
  have hlt : m-r ≤ m+r := by linarith
  have h := primitive_cont hr hz ht ht2
  have hd := fun x hx => primitive_deriv (x:=x) hr hx hz ht ht2
  have hi : IntervalIntegrable (fun x => arc m r x/(x+z)) volume (m-r) (m+r) := by
    apply intervalIntegrable_deriv_of_nonneg (g:=primitiveArc m r z t)
    · rwa [uIcc_of_le hlt]
    · rw [min_eq_left hlt,max_eq_right hlt];exact hd
    rw [min_eq_left hlt,max_eq_right hlt]
    exact fun x hx => div_nonneg (arc_pos hx).le (by linarith [hx.1])
  refine ⟨hi,?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le hlt h hd hi]
  have h1 : t*arccos (twist m r z (m-r)) = 0 := by
    rcases ht.eq_or_lt with h0|h0
    · subst t;rw [zero_mul]
    have ha : r < m+z := by nlinarith
    have hh : twist m r z (m-r) = 1 := by
      rw [twist,div_eq_iff (mul_pos hr (show 0 < m-r+z by linarith)).ne'];ring
    rw [hh,arccos_one,mul_zero]
  have h2 : twist m r z (m+r) = -1 := by
    rw [twist,div_eq_iff (mul_pos hr (show 0 < m+r+z by linarith)).ne'];ring
  simp only [primitiveArc,h1,h2,arcAngle,arc,show m-(m-r)=r by ring,show m-(m+r) = -r by ring,
    neg_sq,sub_self,sqrt_zero,neg_div,div_self hr.ne',arccos_neg_one,arccos_one]
  ring

end ManovaMoments
