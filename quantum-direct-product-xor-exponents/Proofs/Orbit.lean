module

public import Proofs.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reflection around a prepared state costs twice the preparation budget.
The resulting real orbit satisfies the Chebyshev recurrence exactly. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers
open scoped Classical
variable {A I : Type} [Fintype I] {t q : ℕ} {u v : Cube A → Vec I}

def mirror (a : Vec I) : End I where
  toFun x := (2*dot a x) • a - x
  map_add' x y := by rw [add_right,mul_add,add_smul];abel
  map_smul' c x := by rw [scale_right,mul_left_comm,mul_smul,smul_sub];rfl

theorem mirror_eq (a x : Vec I) : mirror a x = (2*dot a x) • a - x := rfl

theorem mirror_dot {a : Vec I} (h : dot a a=1) (x y : Vec I) :
    dot (mirror a x) (mirror a y) = dot x y := by
  rw [mirror_eq,mirror_eq,dot_sub,sub_right,sub_right,dot_scale,dot_scale,scale_right,scale_right,
    h,dot_comm x a];ring

theorem reflection (h : Pure A I t u) (hv : Pure A I q v) :
    Pure A I (q+2*t) (fun x => mirror (u x) (v x)) := by
  induction h generalizing q v with
  | start a ha => exact hv.free ⟨mirror a,mirror_dot ha⟩
  | @free t u _ G ih =>
    obtain ⟨H,he⟩ := G.adjoint
    have hh (w) : G.act (H.act w) = w := by
      by_contra hn
      have h := dot_ne (sub_ne_zero.mpr hn)
      apply h
      rw [dot_sub,sub_right,sub_right,dot_comm w (G.act _),G.preserve,he,H.preserve]
      ring
    convert (ih (hv.free H)).free G using 1
    funext x
    rw [mirror_eq,mirror_eq,map_sub,map_smul,hh,he]
  | @query t u _ j ih =>
    rw [show q+2*(t+1)=q+1+2*t+1 by omega]
    convert (ih (hv.query j)).query j using 1
    funext x
    have he := dot_shift j u v x
    rw [mirror_eq]
    change (2 * dot (shift j u x) (v x)) • shift j u x - v x =
      fun i => phase x (j i) * mirror (u x) (shift j v x) i
    rw [he,mirror_eq]
    ext i
    simp only [shift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination v x i * phase_sq x (j i)

def orbit (b a : Vec I) : ℕ → Vec I
  | 0 => a
  | i+1 => Layers.diag b (mirror a (orbit b a i))

variable {b a : Vec I}

theorem orbit_pure (h : Pure A I t u) (hb : ∀ i,b i*b i=1) (i : ℕ) :
    Pure A I (t+i*(2*t)) (fun x => orbit b (u x) i) := by
  induction i with
  | zero => simpa [orbit] using h
  | succ i ih =>
    rw [Nat.succ_mul,←add_assoc]
    exact (reflection h ih).free (signs b hb)

theorem orbit_one (ha : dot a a=1) : orbit b a 1 = Layers.diag b a := by
  rw [orbit,orbit,mirror_eq,ha,mul_one,two_smul,add_sub_cancel_right]

theorem orbit_dot (ha : dot a a=1) (hb : ∀ i,b i*b i=1) (i j : ℕ) :
    dot (orbit b a (i+1)) (orbit b a (j+1)) = dot (orbit b a i) (orbit b a j) := by
  rw [orbit,orbit]
  exact ((signs b hb).preserve _ _).trans (mirror_dot ha _ _)

structure Track (p : ℕ → Vec I) (c : ℝ) : Prop where
  norm : ∀ i,dot (p i) (p i)=1
  next : ∀ i,dot (p i) (p (i+1))=c
  recurrence : ∀ i,p (i+2)=(2*c) • p (i+1)-p i

theorem orbit_track (ha : dot a a=1) (hb : ∀ i,b i*b i=1) :
    Track (orbit b a) (dot a (Layers.diag b a)) := by
  constructor
  · intro i
    induction i with
    | zero => exact ha
    | succ i ih => rw [orbit_dot ha hb,ih]
  · intro i
    induction i with
    | zero => rw [orbit_one ha,orbit]
    | succ i ih => rw [orbit_dot ha hb,ih]
  intro i
  induction i with
  | zero =>
    rw [orbit,orbit_one ha,orbit,mirror_eq,map_sub,map_smul]
    have hh : Layers.diag b (Layers.diag b a)=a := by ext;simp [←mul_assoc,hb]
    rw [orbit_one ha,hh]
  | succ i ih =>
    conv => lhs;rw [orbit,ih,map_sub,map_smul,map_sub,map_smul]
    rfl

end DirectProduct.Counting
