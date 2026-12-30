module

public import Proofs.Geo.Axes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

/-! Even cyclic groups acting by rotation. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ}

open Real
variable {r : ℕ} [NeZero r]

def ray (r : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((t / r * π : ℝ) : ℂ) * Complex.I)

lemma ray_cont (r : ℕ) : Continuous (ray r) := by unfold ray;fun_prop

@[simp] lemma ray_norm (r : ℕ) (t : ℝ) : ‖ray r t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] lemma ray_zero (r : ℕ) : ray r 0 = 1 := by simp [ray]

lemma ray_add (r : ℕ) (s t : ℝ) : ray r (s+t) = ray r s * ray r t := by
  simp [ray,add_div,add_mul,Complex.exp_add]

lemma ray_half (r : ℕ) [NeZero r] : ray r r = -1 := by
  rw [ray,div_self (by exact_mod_cast NeZero.ne r),one_mul]
  exact Complex.exp_pi_mul_I

lemma ray_period (r : ℕ) [NeZero r] : ray r (2*r) = 1 := by
  rw [two_mul,ray_add,ray_half,neg_mul_neg,one_mul]

lemma ray_top {t : ℝ} (h : 0 ≤ t) (l : t ≤ r) (z : (ray r t).re = 0) :
    0 < (ray r t).im := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have a : 0 < t := h.lt_of_ne (by rintro rfl;simp at z)
  have b : t < r := l.lt_of_ne (by rintro rfl;simp [ray_half] at z)
  simp only [ray,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one hr).mpr b))

lemma ray_bot {t : ℝ} (h : r ≤ t) (l : t ≤ 2*r) (z : (ray r t).re = 0) :
    (ray r t).im < 0 := by
  have e : ray r t = -ray r (t-r) := by
    conv_lhs => rw [←sub_add_cancel t (r:ℝ),ray_add,ray_half,mul_neg_one]
  rw [e,Complex.neg_re,neg_eq_zero] at z
  rw [e,Complex.neg_im,neg_lt_zero]
  exact ray_top (by linarith) (by linarith) z

def phase (a : ZMod (2*r)) := ray r a.val

lemma phase_nat (n : ℕ) : phase (n : ZMod (2*r)) = ray r n := by
  unfold phase
  rw [ZMod.val_natCast]
  have hp (s : ℕ) : ray r (((2*r)*s : ℕ) : ℝ) = 1 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ,Nat.cast_add,ray_add,ih,one_mul,Nat.cast_mul,Nat.cast_ofNat,ray_period]
  have e := Nat.mod_add_div n (2*r)
  have q := congrArg (fun u : ℕ => ray r u) e
  rwa [Nat.cast_add,ray_add,hp,mul_one] at q

omit [NeZero r] in
@[simp] lemma phase_zero : phase (0 : ZMod (2*r)) = 1 := by simp [phase]

@[simp] lemma phase_norm (a : ZMod (2*r)) : ‖phase a‖ = 1 := by simp [phase]

lemma phase_add (a b : ZMod (2*r)) : phase (a+b) = phase a * phase b := by
  have e : ((a.val+b.val : ℕ) : ZMod (2*r)) = a+b := by simp
  rw [←e,phase_nat,Nat.cast_add,ray_add]
  rfl

lemma phase_half : phase (r : ZMod (2*r)) = -1 := by rw [phase_nat,ray_half]

lemma phase_ne {a : ZMod (2*r)} (h : a ≠ 0) : phase a ≠ 1 := by
  have hp : 0 < (a.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using h)
  have hl : (a.val : ℝ) < 2*r := by exact_mod_cast ZMod.val_lt a
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  intro e
  have ray_pos {t : ℝ} (h : 0 < t) (l : t < r) : 0 < (ray r t).im := by
    simp only [ray,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one hr).mpr l))
  unfold phase at e
  rcases lt_trichotomy (a.val:ℝ) r with q|q|q
  · have := ray_pos hp q
    rw [e] at this; simp at this
  · rw [q,ray_half] at e
    norm_num at e
  have := ray_pos (t:=a.val-r) (by linarith) (by linarith)
  have eq := ray_add r (a.val-r) r
  rw [sub_add_cancel,e,ray_half,mul_neg_one] at eq
  rw [show ray r (a.val-r) = -1 from neg_injective (by simpa using eq.symm)] at this
  simp at this

end CyclicBar.Geo
