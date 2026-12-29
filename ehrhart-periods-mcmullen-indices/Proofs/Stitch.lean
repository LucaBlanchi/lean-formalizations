module

public import Proofs.Shear
public import Proofs.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace EhrhartCaps
open Set
variable {ι J : Type} {D : ℕ} {P Q : Set (ι → ℝ)}

namespace Cut

variable (C : Cut ι)
def far := {x ∈ C.region | 0 ≤ C.height x}

theorem far_convex : Convex ℝ C.far := by
  rintro x ⟨hx,h⟩ y ⟨hy,k⟩ u v hu hv he
  refine ⟨C.convex hx hy hu hv he,?_⟩
  rw [C.affine _ _ _ _ he]
  exact add_nonneg (mul_nonneg hu h) (mul_nonneg hv k)

theorem beyond_far : C.beyond ⊆ C.far := fun _ h => ⟨h.1,h.2.le⟩
theorem base_far : C.base ⊆ C.far := fun _ h => ⟨h.1,h.2.ge⟩

theorem crossing (hq : Convex ℝ Q) (hqb : C.base ⊆ Q) (hqf : Q ⊆ C.far)
    {x y : ι → ℝ} (hx : x ∈ C.cap) (hy : y ∈ Q) :
    segment ℝ x y ⊆ Q ∪ C.cap := by
  rintro _ ⟨u,v,hu,hv,he,rfl⟩
  have hm := C.affine x y u v he
  by_cases hz : C.height (u • x + v • y) ≤ 0
  · exact .inr ⟨C.convex hx.1 (hqf hy).1 hu hv he,hz⟩
  left
  have hy' : 0 < C.height y := by nlinarith [hx.2]
  let r := C.height y/(C.height y-C.height x)
  have hc : 0 < C.height y-C.height x := by linarith [hx.2]
  have hr : 0 < r := div_pos hy' hc
  have hr' : r ≤ 1 := (div_le_one hc).mpr (by linarith [hx.2])
  have hp : u ≤ r := by
    apply (le_div_iff₀ hc).mpr
    rw [show v = 1-u by linarith] at hm hz
    linarith
  let z := r • x + (1-r) • y
  have h : z ∈ Q := by
    apply hqb
    have e : r + (1-r) = 1 := by ring
    refine ⟨C.convex hx.1 (hqf hy).1 hr.le (sub_nonneg.mpr hr') e,?_⟩
    rw [C.affine _ _ _ _ e]
    unfold r
    field_simp
    ring
  have e : (u/r) • z + (1-u/r) • y = u • x + v • y := by
    ext i
    simp only [z,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    rw [show v=1-u by linarith]
    field_simp
    ring
  rw [←e]
  exact hq h hy (div_nonneg hu hr.le) (sub_nonneg.mpr ((div_le_one hr).mpr hp)) (by ring)

theorem attach (hq : Convex ℝ Q) (hqb : C.base ⊆ Q) (hqf : Q ⊆ C.far) :
    Convex ℝ (Q ∪ C.cap) ∧ Q ∩ C.cap = C.base := by
  constructor
  · rw [convex_iff_segment_subset]
    rintro x (hx|hx) y (hy|hy)
    · exact (hq.segment_subset hx hy).trans subset_union_left
    · rw [segment_symm];exact C.crossing hq hqb hqf hy hx
    · exact C.crossing hq hqb hqf hx hy
    · exact (C.conv.segment_subset hx hy).trans subset_union_right
  · ext x
    exact ⟨fun h => ⟨h.2.1,le_antisymm h.2.2 (hqf h.1).2⟩,fun h => ⟨hqb h,C.base_subset h⟩⟩

structure Regular (D : ℕ) (C : Cut ι) : Prop where
  cap : Polytope C.cap D
  base : Polytope C.base 1
  ne : C.base.Nonempty

theorem Regular.place {C : Cut ι} (h : Regular D C) {e : (J → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    {p : J → ℝ} (he : Unimod e) (hp : Grid p) : Regular D (C.place e p) := by
  constructor
  · rw [cap_place]; exact place_poly _ _ he hp h.cap
  · rw [base_place]; exact place_poly _ _ he hp h.base
  · rw [base_place]; exact h.ne.image _

end Cut

theorem L_union [Fintype ι] (hp : IsCompact P) (hq : IsCompact Q) (h : (P ∩ Q).Nonempty) :
    L (P ∪ Q) = L P + L Q - L (P ∩ Q) := by
  funext n
  have hu : points (P ∪ Q) n = points P n ∪ points Q n := by
    ext x
    constructor
    · rintro ⟨g,y,(hy|hy),e⟩
      · exact .inl ⟨g,y,hy,e⟩
      · exact .inr ⟨g,y,hy,e⟩
    · rintro (⟨g,y,hy,e⟩|⟨g,y,hy,e⟩)
      · exact ⟨g,y,.inl hy,e⟩
      · exact ⟨g,y,.inr hy,e⟩
  have hi : points (P ∩ Q) n = points P n ∩ points Q n := by
    ext x
    constructor
    · rintro ⟨g,y,hy,e⟩
      exact ⟨⟨g,y,hy.1,e⟩,⟨g,y,hy.2,e⟩⟩
    · rintro ⟨⟨g,y,hy,rfl⟩,_,z,hz,e⟩
      by_cases hn : n=0
      · exact ⟨g,_,h.choose_spec,by simp [hn]⟩
      have ez : z=y := by simpa [inv_smul_smul₀ (show (n:ℝ) ≠ 0 by positivity)] using congrArg ((n:ℝ)⁻¹ • ·) e
      exact ⟨g,y,⟨hy,ez ▸ hz⟩,rfl⟩
  simp only [L,Pi.sub_apply,Pi.add_apply,hu,hi]
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Set.ncard_union_add_ncard_inter _ _ (finite_points hp n) (finite_points hq n)

variable [Fintype ι] (C : J → Cut ι) (A : Set (ι → ℝ))

def body (s : Finset J) := A ∪ ⋃ i ∈ s, (C i).cap

theorem stitch (ha : Polytope A 1)
    (hr : ∀ i, Cut.Regular D (C i)) (hb : ∀ i, (C i).base ⊆ A)
    (hf : ∀ i, A ⊆ (C i).far) (hd : ∀ i j, i ≠ j → (C j).cap ⊆ (C i).beyond)
    (s : Finset J) :
    Polytope (body C A s) D ∧
    IsPolynomial (L (body C A s) - ∑ i ∈ s, L (C i).cap) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [body] using And.intro (ha.integral D) (integral_poly ha)
  | @insert i s hi ih =>
    have e : body C A (insert i s) = body C A s ∪ (C i).cap := by
      unfold body;rw [Finset.set_biUnion_insert];rw [union_comm ((C i).cap),← union_assoc]
    have far : body C A s ⊆ (C i).far := union_subset (hf i) (iUnion₂_subset fun j hj =>
      (hd i j (fun eq => hi (eq ▸ hj))).trans (C i).beyond_far)
    obtain ⟨hc,he⟩ := (C i).attach ih.1.convex ((hb i).trans subset_union_left) far
    rw [e]
    constructor
    · rw [←hc.convexHull_eq]; exact ih.1.hull_union (hr i).cap
    · rw [L_union ih.1.compact (hr i).cap.compact (he.symm ▸ (hr i).ne), he, Finset.sum_insert hi]
      convert ih.2.sub (integral_poly (hr i).base) using 1
      abel
end EhrhartCaps
