module

public import Proofs.Place
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace Mnev
open Side
namespace Quad

variable (q : Quad) (a : Scale)

lemma abc : tri (q.point a A) (q.point a B) (q.point a C) = .lt := by
  rw [tri,neg_iff]
  convert (show -(a.d^2/q.g) < 0 by have := q.gpos; have := a.dpos; exact neg_neg_of_pos (by positivity)) using 1
  simp only [det,point,atPoint,dot,X,Z]; ring

lemma abd : tri (q.point a A) (q.point a B) (q.point a D) = .lt := by
  rw [tri,neg_iff]
  convert (show -(a.d^2/q.h) < 0 by have := q.hpos; have := a.dpos; exact neg_neg_of_pos (by positivity)) using 1
  simp only [det,point,atPoint,dot,X,Z]; ring

lemma acd : tri (q.point a A) (q.point a C) (q.point a D) = .lt := by
  rw [tri,neg_iff]
  convert mul_neg_of_pos_of_neg (show 0 < a.d^2/(q.g*q.h) by
    have := q.gpos; have := q.hpos; have := a.dpos; positivity) (sub_neg.mpr q.left) using 1
  simp only [det,point,atPoint,dot,X,Z]; ring

lemma bcd : tri (q.point a B) (q.point a C) (q.point a D) = .lt := by
  rw [tri,neg_iff]
  convert mul_neg_of_pos_of_neg (show 0 < a.d^2/(q.g*q.h) by
    have := q.gpos; have := q.hpos; have := a.dpos; positivity) (sub_neg.mpr q.right) using 1
  simp only [det,point,atPoint,dot,X,Z]; field_simp [q.gpos.ne',q.hpos.ne']; ring

lemma internal (q' : Quad) (a' : Scale) (i j k : Side) :
    tri (q.point a i) (q.point a j) (q.point a k) = tri (q'.point a' i) (q'.point a' j) (q'.point a' k) := by
  have cyl (r : Quad) (s : Scale) (u v w : Side)
      (e : tri (r.point s u) (r.point s v) (r.point s w) = .lt) :
      tri (r.point s v) (r.point s w) (r.point s u) = .lt ∧
      tri (r.point s w) (r.point s u) (r.point s v) = .lt ∧
      tri (r.point s v) (r.point s u) (r.point s w) = .gt ∧
      tri (r.point s w) (r.point s v) (r.point s u) = .gt ∧
      tri (r.point s u) (r.point s w) (r.point s v) = .gt := by
    rw [← rot (r.point s u) (r.point s v), rot (r.point s w) (r.point s u),
      swap (r.point s v) (r.point s u),swap (r.point s w) (r.point s v),
      ← rot (r.point s u) (r.point s v),swap (r.point s u) (r.point s w),
      rot (r.point s w) (r.point s u),e]
    decide
  have du (u v : H) : tri u v v = .eq := by rw [rot,dup]
  have dt (u v : H) : tri u v u = .eq := by rw [← rot u,dup]
  have a1 := cyl q a _ _ _ (q.abc a)
  have a2 := cyl q a _ _ _ (q.abd a)
  have a3 := cyl q a _ _ _ (q.acd a)
  have a4 := cyl q a _ _ _ (q.bcd a)
  have b1 := cyl q' a' _ _ _ (q'.abc a')
  have b2 := cyl q' a' _ _ _ (q'.abd a')
  have b3 := cyl q' a' _ _ _ (q'.acd a')
  have b4 := cyl q' a' _ _ _ (q'.bcd a')
  cases i <;> cases j <;> cases k <;> simp only [dup,du,dt,abc,abd,acd,bcd,a1,a2,a3,a4,b1,b2,b3,b4]

lemma span_AB : (q.point a B).x = (q.point a A).x ∧ (q.point a B).z < (q.point a A).z := by
  simp [point,atPoint,dot,X,Z,a.dpos]

lemma span_AC : (q.point a A).x < (q.point a C).x ∧
    (q.point a C).z - (q.point a A).z = q.x*((q.point a C).x - (q.point a A).x) := by
  have := a.dpos
  have := q.gpos
  simp only [point,atPoint,dot,X,Z,mul_zero]
  exact ⟨by positivity,by ring⟩

lemma span_AD : (q.point a A).x < (q.point a D).x ∧
    (q.point a D).z - (q.point a A).z = q.u*((q.point a D).x - (q.point a A).x) := by
  have := a.dpos
  have := q.hpos
  simp only [point,atPoint,dot,X,Z,mul_zero]
  exact ⟨by positivity,by ring⟩

lemma span_BC : (q.point a B).x < (q.point a C).x ∧
    (q.point a C).z - (q.point a B).z = (q.x+q.g)*((q.point a C).x - (q.point a B).x) := by
  have := a.dpos
  have := q.gpos
  simp only [point,atPoint,dot,X,Z,mul_zero]
  exact ⟨by positivity,by field_simp; ring⟩

lemma span_BD : (q.point a B).x < (q.point a D).x ∧
    (q.point a D).z - (q.point a B).z = (q.u+q.h)*((q.point a D).x - (q.point a B).x) := by
  have := a.dpos
  have := q.hpos
  simp only [point,atPoint,dot,X,Z,mul_zero]
  exact ⟨by positivity,by field_simp; ring⟩

lemma span_equal (e : q.h = q.g) :
    (q.point a D).x = (q.point a C).x ∧ (q.point a C).z < (q.point a D).z := by
  simp only [point,atPoint,dot,X,Z,e]
  exact ⟨trivial,add_lt_add_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right q.left q.gpos) a.dpos) _⟩

lemma span_ratio {t : ℝ} (ht : t < q.x) (e : q.h * (t-q.x) = q.g * (t-q.u)) :
    (q.point a D).x < (q.point a C).x ∧
    (q.point a C).z - (q.point a D).z = t*((q.point a C).x - (q.point a D).x) := by
  have := q.gpos
  have := q.hpos
  have gh : q.g < q.h := by
    by_contra! h
    nlinarith [q.left,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.le)]
  simp only [point,atPoint,dot,X,Z]
  refine ⟨mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt q.gpos gh) a.dpos,?_⟩
  have eq : q.x/q.g - q.u/q.h = t*(1/q.g-1/q.h) := by field_simp; linarith
  linear_combination a.d * eq

end Quad
end Mnev
