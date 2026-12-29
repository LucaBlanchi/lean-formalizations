module
public import Proofs.Third
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.ZMod.Basic
@[expose] public section
noncomputable section
namespace Cheeger.Four
open Finset Classical
open scoped commutatorElement
variable {G : Type} [Group G]

open FreeGroup (of lift lift_apply_of)
abbrev C := ZMod 3
abbrev I := {x : C // x ≠ 0}
abbrev J := I × I
abbrev B := FreeGroup J
abbrev M := C × C × B
abbrev P := Equiv.Perm (M × M)

def turn (i j : C) : B :=
  if h : i ≠ 0 then if k : j ≠ 0 then of (⟨-i,neg_ne_zero.mpr h⟩,⟨-j,neg_ne_zero.mpr k⟩) else 1 else 1

def X (i : C) : Equiv.Perm M where
  toFun p := (i+p.1,p.2.1,turn (i+p.1) p.2.1 * (turn p.1 p.2.1)⁻¹ * p.2.2)
  invFun p := (p.1-i,p.2.1,turn (p.1-i) p.2.1 * (turn p.1 p.2.1)⁻¹ * p.2.2)
  left_inv := by intro p; simp [add_sub_cancel_left,mul_assoc]
  right_inv := by intro p; simp [mul_assoc]

def Y (i : C) : Equiv.Perm M where
  toFun p := (p.1,i+p.2.1,p.2.2)
  invFun p := (p.1,p.2.1-i,p.2.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def A (i : C) : P := Equiv.prodCongr (X i) (Y i)
def T : P := Equiv.prodComm _ _
def W (i : C) : P := Equiv.prodCongr (Y i) (X i)

theorem invol : T⁻¹ = T := rfl
theorem square : T^2 = 1 := by rw [sq,← invol]; exact inv_mul_cancel _
theorem cube : T^3 = T := by rw [pow_succ,square,one_mul]
theorem xsum (i j : C) : A (i+j) = A i * A j := by
  apply Equiv.Perm.ext; rintro ⟨z,h⟩
  simp [A,Equiv.Perm.mul_apply,X,Y,add_assoc,mul_assoc]
theorem xp (n : ℕ) : (A 1)^n = A n := by
  induction n with
  | zero =>
    apply Equiv.Perm.ext; intro p
    simp [A,X,Y]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,xsum]

def left (t a : G) (j : ℕ) := (t^j)⁻¹*a*t^j
def loop (t a : G) (p : J) := ⁅a^p.1.val.val,(left t a 3)^p.2.val.val⁆

theorem map_left {H : Type} [Group H] (f : G →* H) (t a : G) (j : ℕ) :
    f (left t a j) = left (f t) (f a) j := by simp [left]
theorem map_loop {H : Type} [Group H] (f : G →* H) (t a : G) (i : J) :
    f (loop t a i) = loop (f t) (f a) i := by simp [loop,map_left,map_commutatorElement]

theorem switch (i : C) : T*A i*T = W i := rfl
theorem second (n : ℕ) : (left T (A 1) 3)^n = W n := by
  rw [left,cube]
  have e : ∀ a : P, (T⁻¹*a*T)^n = T⁻¹*a^n*T := by
    intro a;induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,pow_succ]; group
  rw [e,xp,invol,switch]

def origin (w : B) : M := (0,0,w)
theorem run (p : J) (w : B) (y : M) :
    (loop T (A 1) p (origin w,y)).1 = origin (of p*w) := by
  rcases p with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  simp only [loop,xp,second,ZMod.natCast_zmod_val,commutatorElement_def,Equiv.Perm.mul_apply]
  change X i (Y j ((X i)⁻¹ ((Y j)⁻¹ (origin w)))) = _
  simp [Equiv.Perm.inv_def,X,Y,origin,turn,hi,hj]

theorem back (p : J) (w : B) (y : M) :
    ((loop T (A 1) p)⁻¹ (origin w,y)).1 = origin ((of p)⁻¹*w) := by
  rcases p with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  simp only [loop,xp,second,ZMod.natCast_zmod_val,commutatorElement_def]
  change Y j (X i ((Y j)⁻¹ ((X i)⁻¹ (origin w)))) = _
  simp [Equiv.Perm.inv_def,X,Y,origin,turn,hi,hj]

def showLoops : B →* P := lift (loop T (A 1))

theorem track (z w : B) (y : M) : (showLoops z (origin w,y)).1 = origin (z*w) := by
  induction z using FreeGroup.induction_on generalizing w y with
  | one => simp
  | of i => simp only [showLoops,lift_apply_of,run]
  | mul x z a b =>
    rw [map_mul,Equiv.Perm.mul_apply,mul_assoc]
    generalize h : showLoops z (origin w,y) = v
    have e := b w y;rw [h] at e
    rw [← Prod.eta v,e];exact a _ _
  | inv_of i _ => simp only [showLoops,map_inv,lift_apply_of,back]

theorem free : Function.Injective showLoops := by
  intro u v e
  have t := track u 1 (origin 1)
  rw [e,track] at t
  simpa [origin] using t.symm
end Cheeger.Four
