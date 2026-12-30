module

public import Proofs.Hermitian
import Mathlib.Tactic.Linarith

/-! Complex Hermitian test forms give the same one-letter prices.
A real-linear functional is evaluated only on Hermitian rank-one matrices. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Hermitian
open Finset
open scoped Classical
variable {X Y A : Type} [Fintype X]

abbrev Form (X : Type) := (X → X → ℂ) →ₗ[ℝ] ℝ

def projector (u : X → ℂ) : X → X → ℂ :=
  fun i j => ⟨(u i).re*(u j).re + (u i).im*(u j).im,(u i).im*(u j).re - (u i).re*(u j).im⟩

def contractive (enc : X → Cube A) (z : ℝ) (P : Form X) :=
  ∀ i v,z^2 * P (projector (flipAt enc i v)) ≤ P (projector v)

def searchPrice (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (z : ℝ) :=
  sInf {c | ∃ P,contractive enc z P ∧ c = P 1 ∧
    ∀ a v,(∑ x,if R x a then p x * weight (v x) else 0) ≤ P (projector v)}

def xorPrice (enc : X → Cube A) (τ : Vec X) (z : ℝ) :=
  sInf {c | ∃ P,contractive enc z P ∧ c = P 1 ∧
    ∀ v,weight (∑ x,(τ x:ℂ) * v x) ≤ P (projector v)}

variable {enc : X → Cube A} {z : ℝ}

def extendForm (P : MetricForm X) : Form X :=
  P.comp ({ toFun := fun M i j => (M i j).re
            map_add' := by intros;rfl
            map_smul' := by intros;ext;simp } : (X → X → ℂ) →ₗ[ℝ] Kernel X)

def restrictForm (P : Form X) : MetricForm X :=
  P.comp ({ toFun := fun M i j => (M i j:ℂ)
            map_add' := by intros;ext;simp
            map_smul' := by intros;ext;simp } : Kernel X →ₗ[ℝ] (X → X → ℂ))

omit [Fintype X] in
theorem extend_test (P : MetricForm X) (v : X → ℂ) :
    extendForm P (projector v) = P (ray (re v)) + P (ray (im v)) :=
  map_add P (ray (re v)) (ray (im v))

omit [Fintype X] in
theorem restrict_test (P : Form X) (v : Vec X) :
    restrictForm P (ray v) = P (projector (extendState v)) := by
  apply congrArg P
  funext i j; apply Complex.ext <;> simp [projector,ray,extendState]

omit [Fintype X] in
theorem extend_contraction {P : MetricForm X}
    (h : ∀ i v,z^2 * P (ray (toggle enc i v)) ≤ P (ray v)) : contractive enc z (extendForm P) := by
  intro i v
  rw [extend_test,extend_test,mul_add,flipAt,re_mult,im_mult]
  exact add_le_add (h i (re v)) (h i (im v))

omit [Fintype X] in
theorem restrict_contraction {P : Form X} (h : contractive enc z P) (i : A) (v : Vec X) :
    z^2 * restrictForm P (ray (toggle enc i v)) ≤ restrictForm P (ray v) := by
  have e : extendState (toggle enc i v) = flipAt enc i (extendState v) := by
    ext; simp [extendState,toggle,flipAt,mult]
  rw [restrict_test,restrict_test,e]
  exact h i _

theorem search_equal (R : X → Y → Prop) (p : Vec X) : searchPrice enc R p z = value enc R p z := by
  unfold searchPrice value
  congr 1
  ext c
  constructor
  · rintro ⟨P,h,rfl,hl⟩
    refine ⟨restrictForm P,⟨fun a v => ?_,restrict_contraction h⟩,?_⟩
    · rw [restrict_test]
      simpa [accepted,weight,extendState] using hl a (extendState v)
    apply congrArg P
    ext;simp
  rintro ⟨P,⟨h,hc⟩,rfl⟩
  refine ⟨extendForm P,extend_contraction hc,rfl,fun a v => ?_⟩
  rw [extend_test]
  refine le_trans (le_of_eq ?_) (add_le_add (h a (re v)) (h a (im v)))
  simp only [accepted,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp [weight,re,im,mul_add]

theorem xor_equal (τ : Vec X) : xorPrice enc τ z = cohValue enc τ z := by
  unfold xorPrice cohValue
  congr 1
  ext c
  constructor
  · rintro ⟨P,h,rfl,hl⟩
    refine ⟨restrictForm P,⟨fun v => ?_,restrict_contraction h⟩,?_⟩
    · rw [restrict_test]
      simpa [dot,weight,extendState,Complex.re_sum,Complex.im_sum] using hl (extendState v)
    apply congrArg P
    ext;simp
  rintro ⟨P,⟨h,hc⟩,rfl⟩
  refine ⟨extendForm P,extend_contraction hc,rfl,fun v => ?_⟩
  rw [extend_test]
  simpa [dot,weight,re,im,Complex.re_sum,Complex.im_sum] using add_le_add (h (re v)) (h (im v))

end DirectProduct.Hermitian
