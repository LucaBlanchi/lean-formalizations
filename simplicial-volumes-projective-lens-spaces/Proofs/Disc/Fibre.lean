module

public import Proofs.Disc.Coordinates
public import Proofs.Disc.Weights

/-! The fibre coordinate raised to the order of the cyclic action. -/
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

def unitZ (j : Bool) (x : Sphere 4) :=
  axisZ j x / (max (1/2:ℝ) ‖axisZ j x‖ : ℝ)

lemma unitZ_cont (j : Bool) : Continuous (unitZ j) := by
  have t : Continuous (axisZ j) := (continuous_apply _).comp continuous_subtype_val
  exact t.div (Complex.continuous_ofReal.comp (continuous_const.max t.norm))
    fun x => Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_max_of_lt_left (by norm_num)))

lemma unitZ_norm {j : Bool} {x : Sphere 4} (e : hopf x ∈ hemi j) :
    ‖unitZ j x‖ = 1 := by
  rw [unitZ,max_eq_right (axis_large e),norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (axis_nonzero e))]

lemma unitZ_axis {j : Bool} {x : Sphere 4} (e : hopf x ∈ hemi j) :
    unitZ j x * (‖axisZ j x‖:ℂ) = axisZ j x := by
  rw [unitZ,max_eq_right (axis_large e),
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (axis_nonzero e)))]

lemma unitZ_deck (j : Bool) (x : Sphere 4) (v : ZMod r) :
    unitZ j (deck (allowed_odd 1 r) v x) = phase (expand v) * unitZ j x := by
  have t : axisZ j (deck (allowed_odd 1 r) v x) = phase (expand v) * axisZ j x := rfl
  rw [unitZ,unitZ,t,norm_mul,phase_norm,one_mul,mul_div_assoc]

def winding (r : ℕ) [NeZero r] (j : Bool) : C(Odd r 1,ℂ) where
  toFun := Quotient.lift (fun x => unitZ j x ^ r) (by
    intro x y g
    obtain ⟨v,rfl⟩ := eq_fiber.mp (show πL (allowed_odd 1 r) x = πL _ y from Quotient.sound g)
    rw [unitZ_deck,mul_pow,phase_pow,one_mul])
  continuous_toFun := continuous_quot_lift _ ((unitZ_cont j).pow _)

def fibreD (r : ℕ) [NeZero r] (j : Bool) : C(Disc r,ℂ) :=
  glueD ⟨fun x => (x.1.val:ℂ) * winding r j x.2,
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((winding r j).continuous.comp continuous_snd)⟩
    (ContinuousMap.const _ 0) (by intro x;change ((0:I).val:ℂ) * _ = 0;simp)

lemma winding_inj {j : Bool} {x y : Odd r 1} (h : projectBase r x ∈ hemi j)
    (e : projectBase r x = projectBase r y) (q : winding r j x = winding r j y) : x = y := by
  obtain ⟨a,rfl⟩ := πL_surj _ x
  obtain ⟨b,rfl⟩ := πL_surj _ y
  change hopf a = hopf b at e
  change hopf a ∈ hemi j at h
  change unitZ j a ^ r = unitZ j b ^ r at q
  have g : hopf b ∈ hemi j := e ▸ h
  have v : unitZ j a ≠ 0 := norm_ne_zero_iff.mp (by rw [unitZ_norm h];exact one_ne_zero)
  have f : (unitZ j b / unitZ j a)^r = 1 := by rw [div_pow,←q,div_self (pow_ne_zero _ v)]
  obtain ⟨u,t⟩ := all_phase f
  symm
  apply eq_fiber.mpr
  refine ⟨u,?_⟩
  let c := deck (allowed_odd 1 r) u a
  have w : hopf c = hopf b := (hopf_rot (u:=phase (expand u)) rfl (phase_norm _)).trans e
  have m : hopf c ∈ hemi j := w.symm ▸ g
  have i : ‖axisZ j c‖ = ‖axisZ j b‖ := by
    have d := congrArg (heightD j) w
    rw [hopf_height,hopf_height] at d
    nlinarith [axis_sum j c,axis_sum j b,norm_nonneg (axisZ j c),norm_nonneg (axisZ j b)]
  apply axis_det w m
  have z : unitZ j c = unitZ j b := by unfold c;rw [unitZ_deck,t,div_mul_cancel₀ _ v]
  rw [←unitZ_axis m,←unitZ_axis g,z,i]

end CyclicBar.Geo
