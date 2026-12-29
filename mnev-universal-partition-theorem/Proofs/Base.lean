module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.EquivFin

@[expose] public noncomputable section

namespace Mnev

def sgn (x : ℝ) : Ordering := if x < 0 then .lt else if x = 0 then .eq else .gt

def orient (p q r : ℝ × ℝ) : Ordering :=
  sgn ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1))

@[simp] lemma neg_iff {x : ℝ} : sgn x = .lt ↔ x < 0 := by
  unfold sgn
  split_ifs <;> simp_all

@[simp] lemma zero_iff {x : ℝ} : sgn x = .eq ↔ x = 0 := by
  unfold sgn
  split_ifs <;> simp_all
  linarith

@[simp] lemma pos_iff {x : ℝ} : sgn x = .gt ↔ 0 < x := by
  unfold sgn
  split_ifs <;> simp_all
  · linarith
  · exact lt_of_le_of_ne (by assumption) (Ne.symm (by assumption))

@[simp] lemma sgn_zero : sgn 0 = .eq := zero_iff.mpr rfl

lemma sgn_neg (x : ℝ) : sgn (-x) = (sgn x).swap := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [neg_iff.mpr h,pos_iff.mpr (neg_pos.mpr h)]; rfl
  · simp [h]
  · rw [pos_iff.mpr h,neg_iff.mpr (neg_neg_of_pos h)]; rfl

lemma sgn_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : sgn (a*x) = sgn x := by
  unfold sgn
  have hh : a*x < 0 ↔ x < 0 := by simpa using (mul_lt_mul_iff_right₀ ha : a*x < a*0 ↔ x < 0)
  simp [hh, ha.ne']

lemma sgn_pos' {a : ℝ} (ha : 0 < a) (x : ℝ) : sgn (x*a) = sgn x := by
  rw [mul_comm,sgn_pos ha]

lemma sgn_scale {a : ℝ} (ha : a ≠ 0) {x y : ℝ} (h : sgn x = sgn y) :
    sgn (a*x) = sgn (a*y) := by
  rcases ha.lt_or_gt with e|e
  · rw [← neg_mul_neg,← neg_mul_neg a y,sgn_pos (neg_pos.mpr e),sgn_pos (neg_pos.mpr e),
      sgn_neg,sgn_neg,h]
  · rw [sgn_pos e,sgn_pos e,h]

structure H where
  x : ℝ
  y : ℝ
  z : ℝ

def det (p q r : H) : ℝ :=
  p.x * (q.y*r.z - q.z*r.y) + p.y * (q.z*r.x - q.x*r.z) + p.z * (q.x*r.y - q.y*r.x)

def tri (p q r : H) := sgn (det p q r)

lemma rot (p q r : H) : tri p q r = tri q r p := by
  unfold tri det; congr 1; ring

lemma swap (p q r : H) : tri p q r = (tri q p r).swap := by
  unfold tri det; rw [← sgn_neg]; congr 1; ring

@[simp] lemma dup (p q : H) : tri p p q = .eq := by
  unfold tri det; rw [zero_iff]; ring

def H.w (p : H) := p.x + p.y + p.z
def H.pt (p : H) := (p.y/p.w,p.z/p.w)
def lift (p : ℝ × ℝ) : H := ⟨1-p.1-p.2,p.1,p.2⟩
def scl (a : ℝ) (p : H) : H := ⟨a*p.x,a*p.y,a*p.z⟩

lemma tri_scale {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (p q r : H) :
    tri (scl a p) (scl b q) (scl c r) = tri p q r := by
  unfold tri
  convert sgn_pos (mul_pos (mul_pos ha hb) hc) (det p q r) using 2
  simp only [scl,det]; ring

lemma orient_lift (p q r : ℝ × ℝ) : tri (lift p) (lift q) (lift r) = orient p q r := by
  simp only [lift,tri,orient,det]; congr 1; ring

lemma pt_lift (p : H) (h : 0 < p.w) : lift p.pt = scl p.w⁻¹ p := by
  simp only [lift,H.pt,scl,H.mk.injEq]
  refine ⟨?_,by rw [div_eq_inv_mul],by rw [div_eq_inv_mul]⟩
  field_simp
  unfold H.w; ring

lemma tri_pt {p q r : H} (hp : 0 < p.w) (hq : 0 < q.w) (hr : 0 < r.w) :
    orient p.pt q.pt r.pt = tri p q r := by
  rw [← orient_lift,pt_lift p hp,pt_lift q hq,pt_lift r hr,
    tri_scale (inv_pos.mpr hp) (inv_pos.mpr hq) (inv_pos.mpr hr)]

def P (t : ℝ) : H := ⟨1,0,t⟩
def I : H := ⟨0,0,1⟩
def V : H := ⟨0,1,0⟩
def dot (x z : ℝ) : H := ⟨x,1,z⟩

lemma det_P {p q : H} (hp : p.y = 1) (hq : q.y = 1) (t : ℝ) :
    det (P t) p q = q.z - p.z - t*(q.x-p.x) := by
  simp only [P,det,hp,hq]; ring

lemma det_I {p q : H} (hp : p.y = 1) (hq : q.y = 1) :
    det I p q = p.x - q.x := by simp [I,det,hp,hq]

end Mnev
