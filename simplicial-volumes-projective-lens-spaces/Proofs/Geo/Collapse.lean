module

public import Proofs.Geo.Cylinder

/-! Collapsing the complement of an angular region by a deformation of the sphere. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

def Outside (N j : ℕ) : Set (Sphere N) := {x | ∃ i < j, 0 ≤ (x.val i).im}

def weight (j : ℕ) (x : Pt) : ℝ := ∏ i ∈ range j, max (-(x i).im) 0

lemma weight_zero {x : Sphere N} (t : x ∈ Outside N j) : weight j x.val = 0 := by
  obtain ⟨i,p,q⟩ := t
  exact prod_eq_zero (mem_range.mpr p) (max_eq_right (neg_nonpos.mpr q))

lemma positive_pole (q : 0 < j) : ∃ y : Sphere (2*j), weight j (-y.val) ≠ 0 := by
  let d : Pt := fun i => if i < j then Complex.I else 0
  have e : Fits (2*j) d :=
    ⟨fun i p => by simp [d,show ¬i < j by omega],fun i p => by simp [d,show ¬i < j by omega]⟩
  have v : d ≠ 0 := fun h => by simpa [d,q] using congrFun h 0
  refine ⟨⟨unit _ d,unit_mem e v⟩,ne_of_gt (prod_pos ?_)⟩
  intro i hi
  have t := inv_pos.mpr (Real.sqrt_pos.mpr (square_pos e v))
  simp [unit,d,mem_range.mp hi,t]

lemma blend_nonzero (x y : Sphere N) (t : ℝ) (e : x.val = -y.val → t = 1) :
    t • x.val + (1-t) • y.val ≠ 0 := by
  intro h
  have u := eq_neg_of_add_eq_zero_left h
  rw [←neg_smul] at u
  have g := congrArg (square N) u
  rw [square_smul,square_smul,x.property.2,y.property.2] at g
  have b : t = 1/2 := by linarith
  rw [b,show -(1-(1:ℝ)/2) = -(1/2) by ring,neg_smul,←smul_neg] at u
  have := e ((smul_right_injective (Pt) (by norm_num : (1:ℝ)/2 ≠ 0)) u)
  linarith

lemma collapse (q : 0 < j) : ∃ (H : C(I × Sphere (2*j),Sphere (2*j))) (y : Sphere (2*j)),
    (∀ x, H (0,x) = x) ∧ (∀ x ∈ Outside (2*j) j, H (1,x) = y) := by
  obtain ⟨y,e⟩ := positive_pole q
  let t (p : I × Sphere (2*j)) := 1-p.1.val+p.1.val * (weight j p.2.val / weight j (-y.val))
  let v (p : I × Sphere (2*j)) := t p • p.2.val + (1-t p) • y.val
  have g (p : I × Sphere (2*j)) : Fits (2*j) (v p) ∧ v p ≠ 0 :=
    ⟨(p.2.property.1.smul _).add (y.property.1.smul _),
      blend_nonzero _ _ _ (fun h => by simp [t,h,div_self e])⟩
  have hc : Continuous v := by
    have cw : Continuous (fun p : I × Sphere (2*j) => weight j p.2.val) := by
      apply continuous_finsetProd
      intro i _
      exact ((Complex.continuous_im.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd))).neg).max continuous_const
    have ct : Continuous t := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (cw.div_const _))
    exact (ct.smul (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_const.sub ct).smul continuous_const)
  let H : C(I × Sphere (2*j),Sphere (2*j)) := ⟨fun p => ⟨_,unit_mem (g p).1 (g p).2⟩,
    ((unit_cont _).comp_continuous hc g).subtype_mk _⟩
  refine ⟨H,y,fun x => ?_,fun x h => ?_⟩
  · apply Subtype.ext
    change unit _ (v (0,x)) = x.val
    simp [v,t,unit_val]
  apply Subtype.ext
  change unit _ (v (1,x)) = y.val
  simp [v,t,weight_zero h,unit_val]

end CyclicBar.Geo
