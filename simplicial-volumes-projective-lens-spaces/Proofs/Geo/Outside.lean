module

public import Proofs.Geo.Collapse

/-! The antipodal join has only one simplex meeting the open negative angular region. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

def Back (N j : ℕ) : Set (Sphere N) := {x | ∃ i < j, (x.val i).im ≤ 0}

lemma flip (x : Sphere N) (i : ℕ) : (turn (antipodal N) 1 x).val i = -x.val i := by
  simpa using half_turn (antipodal N) x i

lemma flip_outside : Set.MapsTo (turn (antipodal N) 1) (Outside N j) (Back N j) := by
  rintro x ⟨i,p,q⟩
  exact ⟨i,p,by rw [flip,Complex.neg_im];exact neg_nonpos.mpr q⟩

lemma flip_back : Set.MapsTo (turn (antipodal N) 1) (Back N j) (Outside N (j+1)) := by
  rintro x ⟨i,p,q⟩
  exact ⟨i,by omega,by rw [flip,Complex.neg_im];exact neg_nonneg.mpr q⟩

lemma outside_apex (q : 2*j < N) (x : Sphere N) (t : x ∈ First N j)
    (e : x ∈ Outside N j) (s : I) : (apex q).f (s,x) ∈ Outside N j := by
  obtain ⟨i,p,u⟩ := e
  have ht := (x.property.1.smul (1-s.val)).add ((tip q).property.1.smul s.val)
  have hn := toward_nonzero (y:=tip q) (p:=realAt j) (prior_inv j 1)
    (by change 0 < ((Pi.single j (1:ℂ) : Pt) j).re;simp) (first_north t) s
  refine ⟨i,p,?_⟩
  change 0 ≤ ((clamp (tip q) (toward (tip q) (s,x))).val i).im
  rw [clamp_val (w:=toward (tip q) (s,x)) _ ht hn,unit,Pi.smul_apply,Complex.smul_im,smul_eq_mul]
  apply mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
  simpa [toward,tip,pole,p.ne] using mul_nonneg (sub_nonneg.mpr s.property.2) u

lemma back_bent (q : 2*j+1 < N) (x : Sphere N) (t : x ∈ Fan N j 1)
    (e : x ∈ Back N j) (s : I) : (bent 1 q).f (s,x) ∈ Back N j := by
  obtain ⟨i,p,u⟩ := e
  refine ⟨i,p,?_⟩
  change ((clamp (endPt q) (bend 1 q (s,x))).val i).im ≤ 0
  rw [clamp_val _ (bend_fits q _) (bend_nonzero q _ t),unit,Pi.smul_apply,Complex.smul_im,
    smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _))
  simpa [bend,toward,endPt,midPt,tip,pole,p.ne] using
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.property.2) u

lemma lift_inside (H : Contraction U) {c : Sc A X (n+1)} (a : Inside V c) (b : Inside W c)
    (f : V ⊆ U) {T : Set X} (g : ∀ x ∈ V, x ∈ W → ∀ s : I, H.f (s,x) ∈ T) :
    Inside T (H.cone c) := by
  refine (inside_inter a b).map (f:=H.cone) fun x hx => ?_
  have h : Within U x := fun v => f (hx v).1
  rw [H.cone_cell _ h]
  apply carries_cell
  intro z
  obtain ⟨⟨s,w⟩,rfl⟩ := join_surj (n+1) z
  exact (H.run_raise x h s w).symm ▸ g _ (hx w).1 (hx w).2 s

def negative (q : 2*j+1 < N) : Sc A (Sphere N) n →ₗ[A] Sc A (Sphere N) (n+2) :=
  (shift (antipodal N) 1).comp (arc (antipodal N) q)

lemma negative_outside (q : 2*j+1 < N) {c : Sc A (Sphere N) (n+1)}
    (p : Inside (First N j) c) (e : Inside (Outside N j) c) :
    Inside (Outside N (j+1)) (negative q c) := by
  have t := lift_inside (apex (by omega : 2*j < N)) p e first_north (outside_apex _)
  have b := inside_shift _ flip_outside t
  have z := inside_shift _ (meridian_fan (antipodal N)) (apex_support (by omega : 2*j < N) p)
  exact inside_shift _ flip_back (lift_inside (bent 1 q) z b Set.Subset.rfl (back_bent _))

lemma positive_outside (q : 2*j+1 < N) (p : Inside (First N j) c) :
    Inside (Outside N (j+1)) (arc (antipodal N) q c) := by
  refine inside_mono (arc_fan _ q p) fun x h => ⟨j,by omega,?_⟩
  simpa using h.2 0 (by decide)

lemma negative_first (q : 2*j+1 < N) (p : Inside (First N j) c) :
    Inside (First N (j+1)) (negative q c) :=
  inside_shift _ (turn_first _ _) (inside_mono (arc_fan _ q p) fun _ hx => hx.1)

end CyclicBar.Geo
