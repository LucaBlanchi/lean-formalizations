module

public import Proofs.Base

@[expose] public noncomputable section

namespace Mnev

/-- Linear map on homogeneous representatives with columns p,q,r. -/
def transform (p q r x : H) : H :=
  ⟨p.x*x.x + q.x*x.y + r.x*x.z,p.y*x.x + q.y*x.y + r.y*x.z,p.z*x.x + q.z*x.y + r.z*x.z⟩

/-- Intersection certificate in the translated chart of Section 2.
The formulas describe all homogeneous solutions, including the zero
vector. The displayed representatives themselves are nonzero. -/
def Incidences (s g h : ℝ) :=
  let A : H := ⟨0,1,1⟩
  let B : H := ⟨s,1,1⟩
  let L (x : ℝ) : H := ⟨x,0,1⟩
  let C : H := ⟨0,g,g+s⟩
  let D : H := ⟨h*s,h,h+s⟩
  C.y ≠ 0 ∧ D.y ≠ 0 ∧
  (∀ X, det A (L 0) X = 0 ∧ det B (L (-g)) X = 0 ↔
    ∃ t : ℝ, X.x = t*C.x ∧ X.y = t*C.y ∧ X.z = t*C.z) ∧
  (∀ X, det A (L h) X = 0 ∧ det B (L 0) X = 0 ↔
    ∃ t : ℝ, X.x = t*D.x ∧ X.y = t*D.y ∧ X.z = t*D.z) ∧
  (∀ x, det (L x) C D = 0 ↔ x = -g*h/(h-g)) ∧
  (∀ p q r, det p q r ≠ 0 →
    (det (transform p q r (L (-g-1))) (transform p q r C) (transform p q r D) = 0 ↔
      h = g + g^2))

lemma transform_det (p q r a b c : H) :
    det (transform p q r a) (transform p q r b) (transform p q r c) =
      det p q r * det a b c := by
  simp only [transform,det]
  ring

lemma incidences {s g h : ℝ} (hs : s ≠ 0) (hg : 0 < g) (gh : g < h) :
    Incidences s g h := by
  have hh := hg.trans gh
  refine ⟨hg.ne',hh.ne',?_,?_,?_,?_⟩
  · intro X
    simp only [det]
    constructor
    · rintro ⟨u,v⟩
      refine ⟨X.y/g,by linarith,by field_simp,?_⟩
      field_simp
      have ex : X.x = 0 := by linarith
      rw [ex] at v
      linarith
    rintro ⟨t,u,v,w⟩
    rw [u,v,w]
    constructor <;> ring
  · intro X
    simp only [det]
    constructor
    · rintro ⟨u,v⟩
      refine ⟨X.y/h,?_,by field_simp,?_⟩ <;> field_simp <;> linarith
    rintro ⟨t,u,v,w⟩
    rw [u,v,w]
    constructor <;> ring
  · intro x
    rw [eq_div_iff (sub_pos.mpr gh).ne']
    change det ⟨x,0,1⟩ ⟨0,g,g+s⟩ ⟨h*s,h,h+s⟩ = 0 ↔ _
    rw [show det ⟨x,0,1⟩ ⟨0,g,g+s⟩ ⟨h*s,h,h+s⟩ = -s * (x*(h-g)+g*h) by
      unfold det; ring,mul_eq_zero,or_iff_right (neg_ne_zero.mpr hs)]
    constructor <;> intro <;> linarith
  · intro p q r hp
    rw [transform_det,mul_eq_zero,or_iff_right hp]
    rw [show det ⟨-g-1,0,1⟩ ⟨0,g,g+s⟩ ⟨h*s,h,h+s⟩ = s * (h-g-g^2) by
      unfold det; ring,mul_eq_zero,or_iff_right hs]
    constructor <;> intro <;> linarith

end Mnev
