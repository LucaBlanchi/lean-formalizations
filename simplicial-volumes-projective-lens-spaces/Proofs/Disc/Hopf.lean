module

public import Proofs.Geo.Stability

/-! The standard Hopf projection and its descent to all lens spaces. -/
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

theorem hopfTwo : Nat.AtLeastTwo (1+1) := by infer_instance

attribute [local instance] hopfTwo in
def hopfCoord (x : Pt) (j : ℕ) : ℂ :=
  if j = 0 then 2 * x 0 * conj (x 1) else
  if j = 1 then ((‖x 0‖^2 - ‖x 1‖^2 : ℝ) : ℂ) else 0

lemma hopf_mem (x : Sphere 4) : Fits 3 (hopfCoord x.val) ∧ square 3 (hopfCoord x.val) = 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j h
    simp [hopfCoord,show j ≠ 0 by omega,show j ≠ 1 by omega]
  · intro j h
    simp only [hopfCoord,ite_eq_right (show j ≠ 0 by omega)]
    split <;> simp only [Complex.ofReal_im,Complex.zero_im]
  have e := x.property.2
  simp [square,sum_range_succ,x.property.1.1 2 (by decide),x.property.1.1 3 (by decide)] at e
  norm_num [square,sum_range_succ,hopfCoord,norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,←Complex.ofReal_pow,←Complex.ofReal_sub]
  linear_combination (‖x.val 0‖^2+‖x.val 1‖^2+1)*e

def hopf : C(Sphere 4,Sphere 3) where
  toFun x := ⟨_,hopf_mem x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    unfold hopfCoord
    have e (i : ℕ) : Continuous (fun x : Sphere 4 => x.val i) := (continuous_apply i).comp continuous_subtype_val
    split_ifs
    · exact (continuous_const.mul (e 0)).mul (e 1).star
    · exact Complex.continuous_ofReal.comp (((e 0).norm.pow 2).sub ((e 1).norm.pow 2))
    exact continuous_const

lemma hopf_rot {x y : Sphere 4} (e : y.val = u • x.val) (v : ‖u‖ = 1) :
    hopf y = hopf x := by
  apply Subtype.ext
  change hopfCoord y.val = hopfCoord x.val
  rw [e]
  funext j
  simp only [hopfCoord,Pi.smul_apply,smul_eq_mul,norm_mul,v,one_mul,map_mul]
  have q : u * conj u = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,v];norm_num
  split
  · linear_combination 2 * x.val 0 * conj (x.val 1) * q
  rfl

lemma hopf_eq {x y : Sphere 4} (q : πL (allowed_odd 1 r) x = πL (allowed_odd 1 r) y) :
    hopf x = hopf y := by
  obtain ⟨a,rfl⟩ := eq_fiber.mp q
  exact hopf_rot (u:=phase (expand a)) rfl (phase_norm _)

def projectBase (r : ℕ) [NeZero r] : C(Odd r 1,Sphere 3) where
  toFun := Quotient.lift hopf fun _ _ h => hopf_eq (r:=r) (Quotient.sound h)
  continuous_toFun := continuous_quot_lift _ hopf.continuous

lemma projectBase_post (x : Sphere 4) : projectBase r (πL (allowed_odd 1 r) x) = hopf x := rfl

end CyclicBar.Geo
