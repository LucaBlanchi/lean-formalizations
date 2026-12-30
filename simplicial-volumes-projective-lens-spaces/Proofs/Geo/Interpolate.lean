module

public import Proofs.Geo.Monotone

/-! Extrapolating two cyclic label sets with matching carries. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {d t : ℕ}

lemma choose_scale (p : ℕ) [Fact p.Prime] (f : a < b) (g : b ≤ d) :
    ∃ t : ℕ, t*p^a + p^b = p^d ∧ p ∣ t := by
  refine ⟨p^(d-a) - p^(b-a),?_,Nat.dvd_sub
    (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))⟩
  have v := Nat.pow_le_pow_right (Fact.out : p.Prime).pos g
  rw [Nat.sub_mul,←pow_add,←pow_add,Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel f.le,Nat.sub_add_cancel v]

def interp (t : ℕ) (x : ZMod (p^a)) (y : ZMod (p^b)) : ZMod (p^d) :=
  ↑(t * x.val + y.val)

lemma interp_val (h : t*p^a + p^b = p^d) (x : ZMod (p^a)) (y : ZMod (p^b)) :
    (interp (d:=d) t x y).val = t * x.val + y.val := by
  rw [interp,ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [←h]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (ZMod.val_lt x).le) (ZMod.val_lt y)

lemma interp_res (h : t*p^a + p^b = p^d) (e : p ∣ t)
    (x : ZMod (p^a)) (y : ZMod (p^b)) :
    ((interp (d:=d) t x y).val : ZMod p) = (y.val : ZMod p) := by
  rw [interp_val h,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr e,zero_mul,zero_add]

lemma interp_add (h : t*p^a + p^b = p^d)
    (x u : ZMod (p^a)) (y v : ZMod (p^b)) (e : digit x u = digit y v) :
    interp (d:=d) t (x+u) (y+v) = interp t x y + interp t u v ∧
    digit (interp (d:=d) t x y) (interp t u v) = digit y v := by
  let z := interp (d:=d) t (x+u) (y+v)
  let m := interp (d:=d) t x y
  let n := interp (d:=d) t u v
  have q : z.val + p^d * digit y v = m.val + n.val := by
    simp only [z,m,n,interp_val h]
    rw [←h]
    have w := add_digit x u
    rw [e] at w
    linear_combination t*w + add_digit y v
  have r : z = m+n := by
    have j := congrArg (Nat.cast : ℕ → ZMod (p^d)) q
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at j
    exact j
  refine ⟨r,?_⟩
  rw [r,←add_digit m n] at q
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos _) (Nat.add_left_cancel q.symm)

end CyclicBar.Geo
