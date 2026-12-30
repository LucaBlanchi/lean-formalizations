module

public import Proofs.Disc.Compact

/-! Complex coordinates over each of the two closed hemispheres. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

open scoped ComplexConjugate

def slot (j : Bool) := if j then 0 else 1

def axisZ (j : Bool) (x : Sphere 4) := x.val (slot j)

def lon (j : Bool) (x : Sphere 3) := if j then x.val 0 else conj (x.val 0)

lemma axis_sum (j : Bool) (x : Sphere 4) : ‖axisZ j x‖^2 + ‖axisZ (!j) x‖^2 = 1 := by
  have e := x.property.2
  simp [square,sum_range_succ,x.property.1.1 2 (by decide),x.property.1.1 3 (by decide)] at e
  cases j <;> simp [axisZ,slot,add_comm,e]

lemma hopf_lon (j : Bool) (x : Sphere 4) : lon j (hopf x) = 2 * axisZ j x * conj (axisZ (!j) x) := by
  change (if j then hopfCoord x.val 0 else conj (hopfCoord x.val 0)) = _
  cases j <;> simp [hopfCoord,axisZ,slot,map_ofNat];ring

lemma hopf_height (j : Bool) (x : Sphere 4) :
    heightD j (hopf x) = ‖axisZ j x‖^2 - ‖axisZ (!j) x‖^2 := by
  change (if j then (hopfCoord x.val 1).re else -(hopfCoord x.val 1).re) = _
  cases j <;> norm_num [hopfCoord,axisZ,slot,←Complex.ofReal_pow,←Complex.ofReal_sub]

lemma axis_large {j : Bool} {x : Sphere 4} (e : hopf x ∈ hemi j) :
    1/2 ≤ ‖axisZ j x‖ := by
  change 0 ≤ heightD j (hopf x) at e
  rw [hopf_height] at e
  nlinarith [axis_sum j x,norm_nonneg (axisZ j x)]

lemma axis_nonzero {j : Bool} {x : Sphere 4} (e : hopf x ∈ hemi j) : axisZ j x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (axis_large e))

lemma axis_ext (j : Bool) (x y : Sphere 4) (e : axisZ j x = axisZ j y)
    (f : axisZ (!j) x = axisZ (!j) y) : x = y := by
  apply Subtype.ext
  funext i
  rcases i with _|_|i
  · cases j
    · exact f
    exact e
  · cases j
    · exact e
    exact f
  rw [x.property.1.1 _ (by omega),y.property.1.1 _ (by omega)]

lemma axis_det {j : Bool} {x y : Sphere 4} (e : hopf x = hopf y)
    (h : hopf x ∈ hemi j) (v : axisZ j x = axisZ j y) : x = y := by
  have u := congrArg (lon j) e
  rw [hopf_lon,hopf_lon,←v] at u
  exact axis_ext j _ _ v ((starRingEnd ℂ).injective
    (mul_left_cancel₀ (mul_ne_zero (by norm_num) (axis_nonzero h)) u))

lemma sphere2_real (x : Sphere 3) : x.val 1 = ((x.val 1).re:ℂ) := by
  apply Complex.ext <;> simp [x.property.1.2 1 (by decide)]

lemma lon_sum (j : Bool) (x : Sphere 3) : ‖lon j x‖^2 + heightD j x ^2 = 1 := by
  have e := x.property.2
  simp [square,sum_range_succ,x.property.1.1 2 (by decide)] at e
  rw [sphere2_real,Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
  cases j <;> simpa [lon,heightD] using e

lemma base_det (j : Bool) {x y : Sphere 3} (e : lon j x = lon j y)
    (v : heightD j x = heightD j y) : x = y := by
  apply Subtype.ext
  funext i
  rcases i with _|_|i
  · cases j
    · exact (starRingEnd ℂ).injective e
    exact e
  · rw [sphere2_real x,sphere2_real y]
    cases j <;> simpa [heightD] using v
  rw [x.property.1.1 _ (by omega),y.property.1.1 _ (by omega)]

end CyclicBar.Geo
