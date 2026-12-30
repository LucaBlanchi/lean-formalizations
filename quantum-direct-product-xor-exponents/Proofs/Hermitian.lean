module
public import Proofs.Numerals

public import Proofs.QuantumComplex
public import Proofs.AdvRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Diagonal phase compression preserves each admissible complex Rayleigh quotient. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Hermitian
open Layers
open Finset hiding diag
variable {X A : Type} [Fintype X]

abbrev Operator (X : Type) := (X → ℂ) →ₗ[ℂ] (X → ℂ)

def mult (F : Vec X) (v : X → ℂ) := fun x => (F x:ℂ)*v x

def flipAt (enc : X → Cube A) (i : A) := mult (fun x => phase (enc x) (some i))

attribute [local instance] DirectProduct.twoAtLeastTwo in
def feasible (enc : X → Cube A) (F : Vec X) (H : Operator X) :=
  (∀ u v,overlap (H u) v = overlap u (H v)) ∧ (∀ v,H (mult F v) = -mult F (H v)) ∧
  ∀ i v,overlap (H v) v - overlap (H (flipAt enc i v)) (flipAt enc i v) ≤ 2*overlap v v

def bound (enc : X → Cube A) (F : Vec X) :=
  sSup {a : ℝ | ∃ H, feasible enc F H ∧ ∃ v, 0 < overlap v v ∧ a * overlap v v = overlap (H v) v}

variable {enc : X → Cube A} {F : Vec X} {d : X → ℂ}

def re (v : X → ℂ) : Vec X := fun i => (v i).re
def im (v : X → ℂ) : Vec X := fun i => (v i).im

theorem overlap_eq (u v : X → ℂ) :
    overlap u v = dot (re u) (re v) + dot (im u) (im v) := by
  simp [overlap,dot,re,im,sum_add_distrib]

omit [Fintype X] in
theorem re_mult (f : Vec X) (v : X → ℂ) : re (mult f v) = diag f (re v) := by
  ext; simp [re,mult,diag]

omit [Fintype X] in
theorem im_mult (f : Vec X) (v : X → ℂ) : im (mult f v) = diag f (im v) := by
  ext; simp [im,mult,diag]

theorem lift_ok {H : End X} (h : admissible enc F H) : feasible enc F (complexLift H) := by
  have r (v : X → ℂ) : re (complexLift H v) = H (re v) := rfl
  have l (v : X → ℂ) : im (complexLift H v) = H (im v) := rfl
  refine ⟨fun u v => ?_,fun v => ?_,fun i v => ?_⟩
  · rw [overlap_eq,overlap_eq,r,l,r,l,h.1,h.1]
  · have hr : re (complexLift H (mult F v)) = -re (mult F (complexLift H v)) := by
      rw [r,re_mult,h.2.1,re_mult,r]
    have hi : im (complexLift H (mult F v)) = -im (mult F (complexLift H v)) := by
      rw [l,im_mult,h.2.1,im_mult,l]
    funext x
    exact Complex.ext (congrFun hr x) (congrFun hi x)
  · simp only [overlap_eq,r,l,flipAt,re_mult,im_mult]
    have a := h.2.2 i (re v)
    have b := h.2.2 i (im v)
    change dot (H (re v)) (re v) + dot (H (im v)) (im v) -
      (dot (H (toggle enc i (re v))) (toggle enc i (re v)) +
       dot (H (toggle enc i (im v))) (toggle enc i (im v))) ≤ _
    linarith

omit [Fintype X] in
theorem direction (v : X → ℂ) :
    ∃ (d : X → ℂ) (u : Vec X), (∀ x,weight (d x) = 1) ∧ v = mult u d := by
  have h (z : ℂ) : ∃ (d : ℂ) (r : ℝ),weight d = 1 ∧ z = (r:ℂ)*d := by
    by_cases hz : 0 < weight z
    · let r := Real.sqrt (weight z)
      have hr : r ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
      refine ⟨⟨z.re/r,z.im/r⟩,r,?_,?_⟩
      · change (z.re/r)^2 + (z.im/r)^2 = 1
        rw [div_pow,div_pow,← add_div,show r^2 = weight z from Real.sq_sqrt hz.le]
        exact div_self hz.ne'
      apply Complex.ext <;> simp [mul_div_cancel₀ _ hr]
    refine ⟨1,0,by simp [weight],?_⟩
    unfold weight at hz
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  choose d u hd hu using fun x => h (v x)
  exact ⟨d,u,hd,funext hu⟩

def compress (d : X → ℂ) (H : Operator X) : End X where
  toFun := fun u x => (H (mult u d) x).re * (d x).re + (H (mult u d) x).im * (d x).im
  map_add' u v := by
    have e : mult (u+v) d = mult u d + mult v d := by ext; simp [mult,add_mul]
    rw [e,map_add]
    ext; simp; ring
  map_smul' c u := by
    have e : mult (c • u) d = (c:ℂ) • mult u d := by ext; simp [mult,mul_assoc]
    rw [e,map_smul]
    ext; simp; ring

theorem compressed (d : X → ℂ) (H : Operator X) (u v : Vec X) :
    dot (compress d H u) v = overlap (H (mult u d)) (mult v d) := by
  refine sum_congr rfl fun x _ => ?_
  simp [compress,mult];ring

theorem isometry (hd : ∀ x,weight (d x)=1) (u : Vec X) :
    overlap (mult u d) (mult u d) = dot u u := by
  refine sum_congr rfl fun x _ => ?_
  simp [mult]
  unfold weight at hd
  linear_combination u x ^ 2 * hd x

omit [Fintype X] in
theorem embed_diag (d : X → ℂ) (f u : Vec X) :
    mult (diag f u) d = mult f (mult u d) := by
  ext; simp [mult,diag,mul_assoc]

theorem compress_ok {H : Operator X} (h : feasible enc F H) (hd : ∀ x,weight (d x)=1) :
    admissible enc F (compress d H) := by
  refine ⟨fun u v => ?_,fun v => ?_,fun i v => ?_⟩
  · rw [compressed,h.1,dot_comm,compressed]
    simp [overlap,mul_comm]
  · ext x
    simp only [compress,LinearMap.coe_mk,AddHom.coe_mk,embed_diag,h.2.1]
    simp [diag,mult]
    ring
  · have e : mult (toggle enc i v) d = flipAt enc i (mult v d) := embed_diag _ _ _
    rw [compressed,compressed,e,← isometry hd]
    exact h.2.2 _ _

theorem same : bound enc F = signedAdv enc F := by
  unfold bound signedAdv
  congr 1
  ext a
  constructor
  · rintro ⟨H,h,v,hv,he⟩
    obtain ⟨d,u,hd,rfl⟩ := direction v
    rw [isometry hd] at hv he
    exact ⟨_,compress_ok h hd,u,hv,he.trans (compressed d H u u).symm⟩
  rintro ⟨H,h,v,hv,he⟩
  have e : complexLift H (extendState v) = extendState (H v) := by
    funext x; apply Complex.ext <;> simp [complexLift,extendState,← Pi.zero_def]
  exact ⟨_,lift_ok h,extendState v,by rwa [extend_overlap],by rwa [e,extend_overlap,extend_overlap]⟩

end DirectProduct.Hermitian
