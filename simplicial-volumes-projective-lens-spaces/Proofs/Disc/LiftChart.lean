module

public import Proofs.Disc.Fibre

/-! Every point of a hemisphere lifts with prescribed fibre argument. -/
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

lemma coords_pair (a b : ℂ) (e : ‖a‖^2 + ‖b‖^2 = 1) :
    ∃ x : Sphere 4, x.val 0 = a ∧ x.val 1 = b := by
  let f (i : ℕ) := if i = 0 then a else if i = 1 then b else 0
  have g : Fits 4 f := by
    constructor <;> intro i h <;> simp [f,show i ≠ 0 by omega,show i ≠ 1 by omega]
  have h : square 4 f = 1 := by norm_num [square,f,sum_range_succ];exact e
  exact ⟨⟨f,g,h⟩,rfl,rfl⟩

lemma coords_given (j : Bool) (a b : ℂ) (e : ‖a‖^2 + ‖b‖^2 = 1) :
    ∃ x : Sphere 4, axisZ j x = a ∧ axisZ (!j) x = b := by
  cases j
  · obtain ⟨x,g,h⟩ := coords_pair b a ((add_comm _ _).trans e)
    exact ⟨x,h,g⟩
  exact coords_pair a b e

lemma lift_coords {j : Bool} (y : Sphere 3) (e : y ∈ hemi j)
    (u : ℂ) (h : ‖u‖ = 1) : ∃ x : Sphere 4, hopf x = y ∧ unitZ j x = u := by
  change 0 ≤ heightD j y at e
  let t := Real.sqrt ((1+heightD j y)/2)
  have ht : 0 < t := by unfold t;positivity
  have v : t^2 = (1+heightD j y)/2 := Real.sq_sqrt (by positivity)
  let a := u * (t:ℂ)
  have f : ‖a‖ = t := by rw [show a = u * (t:ℂ) from rfl,norm_mul,h,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (by rw [f];exact ht.ne')
  let b := conj (lon j y / (2*a))
  have g : ‖b‖^2 = (1-heightD j y)/2 := by
    unfold b
    rw [RCLike.norm_conj,norm_div,norm_mul,f]
    norm_num
    field_simp
    nlinarith [lon_sum j y,congrArg (fun z : ℝ => z*(1-heightD j y)) v]
  obtain ⟨x,xa,xb⟩ := coords_given j a b (by rw [f,v,g];ring)
  have q : hopf x = y := by
    apply base_det j
    · rw [hopf_lon,xa,xb]
      unfold b
      rw [starRingEnd_self_apply,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ha)]
    rw [hopf_height,xa,xb,f,v,g]
    ring
  refine ⟨x,q,?_⟩
  have l : hopf x ∈ hemi j := by rw [q];exact e
  rw [unitZ,max_eq_right (axis_large l),xa,f]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')

lemma winding_surj (r : ℕ) [NeZero r] {j : Bool} (y : Sphere 3) (e : y ∈ hemi j)
    (w : ℂ) (f : ‖w‖ = 1) : ∃ x : Odd r 1, projectBase r x = y ∧ winding r j x = w := by
  obtain ⟨u,h,t⟩ := circle_root r w f
  obtain ⟨x,g,v⟩ := lift_coords y e u h
  exact ⟨πL _ x,g,(congrArg (· ^ r) v).trans t⟩

end CyclicBar.Geo
