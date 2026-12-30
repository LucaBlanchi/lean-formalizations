module

public import Proofs.Top.Seam
public import Proofs.ProjectiveDefs

/-! The affine charts of complex projective space in the projection model. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine
open scoped InnerProductSpace

abbrev Idx (n : ℕ) := Fin (n+1)
variable {a j k : Idx n} {x : Space n}

def basis (a : Idx n) : Projective.Vec n := EuclideanSpace.single a 1
def entry (a j : Idx n) (x : Space n) := (x.val (basis a)) j
def chart (a : Idx n) := {x : Space n | entry a a x ≠ 0}
def read (a : Idx n) (x : Space n) (j : Idx n) := entry a j x / entry a a x

lemma continuous_entry (a j : Idx n) : Continuous (entry a j) := by
  unfold entry
  exact (PiLp.continuous_apply 2 _ j).comp
    (continuous_subtype_val.clm_apply continuous_const)

lemma chart_open (a : Idx n) : IsOpen (chart a) := isOpen_ne_fun (continuous_entry _ _) continuous_const

lemma continuous_read (a j : Idx n) : ContinuousOn (fun x => read a x j) (chart a) :=
  (continuous_entry _ _).continuousOn.div (continuous_entry _ _).continuousOn (fun _ h => h)

lemma entry_ray (a j : Idx n) {v : Projective.Vec n} (p : v ≠ 0) :
    entry a j (ray v p) = Projective.ratio (basis a) v * v j := by
  change proj v (basis a) j = _
  rw [proj_apply]
  rfl

lemma unit_ne (a : Idx n) {v : Projective.Vec n} (p : v ≠ 0) (l : v a ≠ 0) :
    Projective.ratio (basis a) v ≠ 0 := by
  rw [Projective.ratio,basis,EuclideanSpace.inner_single_right,one_mul]
  exact mul_ne_zero (inv_ne_zero (inner_self_ne_zero.mpr p)) (by simpa using l)

lemma in_chart (a : Idx n) {v : Projective.Vec n} (p : v ≠ 0) :
    ray v p ∈ chart a ↔ v a ≠ 0 := by
  change entry _ _ _ ≠ 0 ↔ _
  rw [entry_ray]
  exact ⟨fun h t => h (by rw [t,mul_zero]),fun h => mul_ne_zero (unit_ne _ p h) h⟩

lemma read_ray (a j : Idx n) {v : Projective.Vec n} (p : v ≠ 0) (l : v a ≠ 0) :
    read a (ray v p) j = v j / v a := by
  rw [read,entry_ray,entry_ray,mul_div_mul_left _ _ (unit_ne a p l)]

lemma read_ne (p : x ∈ chart a) (j : Idx n) : read a x j ≠ 0 ↔ x ∈ chart j := by
  obtain ⟨v,hv,e⟩ := x.property
  have t : x = ray v hv := Subtype.ext e.symm
  subst x
  have u := (in_chart _ _).mp p
  rw [read_ray _ _ _ u,in_chart]
  exact div_ne_zero_iff.trans (and_iff_left u)

lemma chart_cover (x : Space n) : ∃ a : Idx n, x ∈ chart a := by
  obtain ⟨v,hv,e⟩ := x.property
  obtain ⟨a,u⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (by ext i;exact h i)
  refine ⟨a,?_⟩
  rw [show x = ray v hv from Subtype.ext e.symm]
  exact (in_chart _ _).mpr u

def vector (a : Idx n) (z : Idx n → ℂ) : Projective.Vec n :=
  WithLp.toLp 2 fun i => if i=a then 1 else z i

lemma vector_apply (a i : Idx n) (z : Idx n → ℂ) :
    vector a z i = if i=a then 1 else z i := rfl
@[simp] lemma vector_unit (a : Idx n) (z : Idx n → ℂ) : vector a z a = 1 := by simp [vector_apply]
lemma vector_ne (a : Idx n) (z : Idx n → ℂ) : vector a z ≠ 0 := by
  intro h
  have e := vector_unit a z
  rw [h] at e
  exact zero_ne_one e

def param (a : Idx n) (z : Idx n → ℂ) := ray (vector a z) (vector_ne a z)

lemma continuous_param (a : Idx n) : Continuous (param a) := by
  have h : Continuous (vector a) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Idx n => ℂ)).comp (f := fun z => (vector a z).ofLp) ?_
    apply continuous_pi
    intro i
    change Continuous fun z => vector a z i
    simp only [vector_apply]
    by_cases t : i=a <;> simp [t] <;> fun_prop
  exact (proj_cont _ h (vector_ne a)).subtype_mk _

lemma param_chart (a : Idx n) (z : Idx n → ℂ) : param a z ∈ chart a :=
  (in_chart _ _).mpr (by simp)

lemma read_param (h : j ≠ a) (z : Idx n → ℂ) : read a (param a z) j = z j := by
  rw [param,read_ray _ _ _ (by simp),vector_unit,vector_apply,ite_eq_right h,div_one]

lemma param_read (p : x ∈ chart a) : param a (read a x) = x := by
  obtain ⟨v,hv,e⟩ := x.property
  have t : x = ray v hv := Subtype.ext e.symm
  subst x
  have q := (in_chart _ _).mp p
  have g : vector a (read a (ray v hv)) = (v a)⁻¹ • v := by
    ext i
    change vector a _ i = (v a)⁻¹ * v i
    rw [vector_apply,read_ray _ _ _ q]
    split
    · subst i;rw [inv_mul_cancel₀ q]
    rw [div_eq_inv_mul]
  apply Subtype.ext
  exact (congrArg proj g).trans (proj_scale (inv_ne_zero q) v)

end Affine

end CapVolume.Top
