module

public import Proofs.Topological

@[expose] public section
open Finset
namespace ProductVolume.Singular
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}

theorem bd_cross_gen {K L : Family} (e : n = p + q) (h : 0 < n)
    (x : C K (p+1)) (y : C L (q+1)) :
    bd (product K L) n (fromGrid K L (stair (p+1) (q+1) (n+1)) x y) =
      fromGrid K L (stair p (q+1) n) (bd K p x) y +
      (-1:ℝ)^p • fromGrid K L (stair (p+1) q n) x (bd L q y) := by
  subst n
  exact bd_cross h x y

/-- Positive-degree real singular homology. We take the image of cycles in
the seminormed quotient by all boundaries, retaining the non-Hausdorff part. -/
def homology (X : Type*) [TopologicalSpace X] (p : ℕ) :=
  (LinearMap.ker (bd (singular X) p)).map
    (LinearMap.range (bd (singular X) (p+1))).mkQ

abbrev Hom (X : Type*) [TopologicalSpace X] (p : ℕ) := ↥(homology X p)

def represent (a : Hom X p) : C (singular X) (p+1) := a.property.choose

def cl (x : C (singular X) (p+1)) (hx : bd (singular X) p x = 0) : Hom X p :=
  ⟨(LinearMap.range (bd (singular X) (p+1))).mkQ x,x,hx,rfl⟩

theorem represent_cycle (a : Hom X p) : bd (singular X) p (represent a) = 0 :=
  a.property.choose_spec.1

theorem cl_represent (a : Hom X p) : cl (represent a) (represent_cycle a) = a :=
  Subtype.ext a.property.choose_spec.2

theorem cl_eq {x y : C (singular X) (p+1)}
    {hx : bd (singular X) p x = 0} {hy : bd (singular X) p y = 0} :
    cl x hx = cl y hy ↔ ∃ z, bd (singular X) (p+1) z = x - y := by
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.eq (LinearMap.range (bd (singular X) (p+1)))

theorem shuffle_left {x x' : C (singular X) (p+1)}
    (y : C (singular Y) (q+1)) (hy : bd (singular Y) q y = 0)
    (z : C (singular X) (p+2)) (hz : bd (singular X) (p+1) z = x - x') :
    ∃ b, bd (singular (X × Y)) (p+q+1) b = shuffle x y - shuffle x' y := by
  refine ⟨together X Y (p+q+2) (fromGrid (singular X) (singular Y)
    (stair (p+2) (q+1) (p+q+2)) z y), ?_⟩
  rw [← bd_together, bd_cross_gen (by omega) (by omega) z y, hz, hy]
  simp [shuffle,cross]

theorem shuffle_right (x : C (singular X) (p+1)) (hx : bd (singular X) p x = 0)
    {y y' : C (singular Y) (q+1)} (z : C (singular Y) (q+2))
    (hz : bd (singular Y) (q+1) z = y - y') :
    ∃ b, bd (singular (X × Y)) (p+q+1) b = shuffle x y - shuffle x y' := by
  refine ⟨(-1:ℝ)^p • together X Y (p+q+2) (fromGrid (singular X) (singular Y)
    (stair (p+1) (q+2) (p+q+2)) x z), ?_⟩
  rw [map_smul,← bd_together, bd_cross_gen (by omega) (by omega) x z, hz, hx]
  rw [map_zero,LinearMap.zero_apply,zero_add,map_smul,smul_smul,← mul_pow]
  simp [shuffle,cross]

/-- The homological cross product via the signed staircase formula. -/
def times (h : 0 < p + q) (a : Hom X p) (b : Hom Y q) : Hom (X × Y) (p+q) :=
  cl (shuffle (represent a) (represent b))
    (shuffle_cycle h _ _ (represent_cycle a) (represent_cycle b))

theorem times_cl (h : 0 < p + q)
    (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
    (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0) :
    times h (cl x hx) (cl y hy) = cl (shuffle x y) (shuffle_cycle h x y hx hy) := by
  let a := cl x hx
  let b := cl y hy
  obtain ⟨z,hz⟩ := cl_eq.mp (cl_represent a)
  obtain ⟨w,hw⟩ := cl_eq.mp (cl_represent b)
  refine Eq.trans (b := cl (shuffle x (represent b)) (shuffle_cycle h _ _ hx (represent_cycle b)))
    (cl_eq.mpr ?_) (cl_eq.mpr ?_)
  · exact shuffle_left _ (represent_cycle b) z hz
  · exact shuffle_right _ hx w hw

theorem volume_cl (x : C (singular X) (p+1)) (hx : bd (singular X) p x = 0) :
    ‖cl x hx‖ = volume (singular X) (p+1) x := rfl

theorem volume_repr (a : Hom X p) : volume (singular X) (p+1) (represent a) = ‖a‖ := by
  rw [← volume_cl _ (represent_cycle a),cl_represent]

theorem main (hp : 0 < p) (hq : 0 < q) (a : Hom X p) (b : Hom Y q) :
    (if p = 2 ∧ q = 2 then 3 / 2 else 5 / 3) * ‖a‖ * ‖b‖ ≤ ‖times (by omega) a b‖ := by
  rw [times,volume_cl,← volume_repr a,← volume_repr b]
  exact lower hp hq _ _ (represent_cycle a) (represent_cycle b)

end
end ProductVolume.Singular
