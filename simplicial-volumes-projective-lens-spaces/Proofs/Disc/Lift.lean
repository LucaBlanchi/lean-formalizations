module

public import Proofs.Disc.Lower

/-! The cyclic subgroup on the smaller lens and a full step in the larger lens. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : ℕ} [NeZero s]

def injectLabel (s : ℕ) (x : ZMod p) : ZMod (p*s) := ↑(x.val*s)

lemma inject_nat (s n : ℕ) : injectLabel s (n : ZMod p) = ↑(n*s) := by
  rw [injectLabel,ZMod.val_natCast]
  have v := congrArg (fun t : ℕ => ((t*s:ℕ):ZMod (p*s))) (Nat.mod_add_div n p)
  rwa [add_mul,mul_right_comm p,Nat.cast_add,Nat.cast_mul (p*s),ZMod.natCast_self,zero_mul,add_zero] at v

omit [NeZero s] in
lemma inject_add (x y : ZMod p) :
    injectLabel s (x+y) = injectLabel s x + injectLabel s y := by
  have e : ((x.val+y.val:ℕ):ZMod p) = x+y := by simp
  rw [←e,inject_nat,add_mul,Nat.cast_add]
  rfl

lemma inject_val (x : ZMod p) : (injectLabel s x).val = x.val*s := by
  rw [injectLabel,ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right
    (ZMod.val_lt x) (NeZero.pos s))]

lemma inject_digit (x y : ZMod p) : digit (injectLabel s x) (injectLabel s y) = digit x y := by
  simp only [digit,inject_val,←add_mul,mul_le_mul_iff_left₀ (NeZero.pos s)]

lemma phase_standard (n : ℕ) : phase (expand (n : ZMod r)) = ray r (2*n) := by
  rw [expand_nat,phase_nat]
  have e : (r:ℝ) * skip r = 2 * period r := by exact_mod_cast period_eq r
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hp : (0:ℝ) < period r := by exact_mod_cast NeZero.pos _
  have f : (↑(n * skip r:ℕ) : ℝ) / period r = 2*n / r := by
    rw [Nat.cast_mul,div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (n:ℝ)*e
  rw [ray,ray,f]

lemma inject_phase (x : ZMod p) : phase (expand (injectLabel s x)) = phase (expand x) := by
  have v := phase_standard (r:=p) x.val
  rw [ZMod.natCast_zmod_val] at v
  have hs : (0:ℝ) < s := by exact_mod_cast NeZero.pos _
  rw [injectLabel,phase_standard,v,ray,ray,Nat.cast_mul,Nat.cast_mul,←mul_assoc,
    mul_div_mul_right _ _ hs.ne']

def spin (r : ℕ) (t : ℝ) (x : Sphere 4) : Sphere 4 :=
  ⟨ray r (2*t) • x.val,⟨by
    intro i e
    simp [x.property.1.1 _ e],by
    intro i e
    simp [x.property.1.1 i (by omega)]⟩,by simpa [square,norm_mul] using x.property.2⟩

omit [NeZero r] in
lemma spin_cont (r : ℕ) : Continuous (Function.uncurry (spin r)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((ray_cont r).comp (continuous_const.mul continuous_fst)).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

omit [NeZero r] in
lemma spin_zero (r : ℕ) (x : Sphere 4) : spin r 0 x = x :=
  Subtype.ext (show ray r (2*0) • x.val = x.val by simp)

lemma spin_one (x : Sphere 4) : spin r 1 x = deck (allowed_odd 1 r) 1 x := by
  have t := phase_standard (r:=r) 1
  rw [Nat.cast_one,Nat.cast_one] at t
  exact Subtype.ext (congrArg (· • x.val) t.symm)

lemma spin_label (t : ℝ) (a : ZMod p) (x : Sphere 4) :
    spin (p*s) t (deck (allowed_odd 1 p) a x) =
      deck (allowed_odd 1 (p*s)) (injectLabel s a) (spin (p*s) t x) := by
  exact Subtype.ext (show ray (p*s) (2*t) • phase (expand a) • x.val =
    phase (expand (injectLabel s a)) • ray (p*s) (2*t) • x.val by
      rw [inject_phase,smul_comm])

end CyclicBar.Geo
