module

public import Proofs.Geo.Tower

/-! Cyclic subgroups of a rotation action, including groups of odd order. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

/-- Odd-dimensional spheres allow arbitrary orders. In even sphere dimension
we only use the antipodal action. -/
def Order (N r : ℕ) := Even N ∨ r = 2

def period (r : ℕ) := if r = 2 then 1 else r
def skip (r : ℕ) := if r = 2 then 1 else 2

instance period_ne (r : ℕ) [NeZero r] : NeZero (period r) := by
  constructor
  unfold period
  split <;> first | decide | exact NeZero.ne _

lemma period_eq (r : ℕ) : r * skip r = 2 * period r := by
  unfold period skip
  split <;> omega

lemma skip_pos (r : ℕ) : 0 < skip r := by unfold skip;split <;> decide

lemma Order.fine (q : Order N r) : Allowed N (period r) := by
  rcases q with e|rfl
  · exact Or.inl e
  exact Or.inr rfl

def expand (a : ZMod r) : ZMod (2*period r) := ↑(a.val * skip r)

omit [NeZero r] in lemma expand_nat (n : ℕ) : expand (n : ZMod r) = ↑(n * skip r) := by
  rw [expand,ZMod.val_natCast]
  have e := congrArg (fun t : ℕ => ((t * skip r : ℕ) : ZMod (2*period r))) (Nat.mod_add_div n r)
  rwa [add_mul,mul_right_comm r,period_eq,Nat.cast_add,Nat.cast_mul (2*period r),
    ZMod.natCast_self,zero_mul,add_zero] at e

omit [NeZero r] in @[simp] lemma expand_zero : expand (0 : ZMod r) = 0 := by simp [expand]
omit [NeZero r] in @[simp] lemma expand_one : expand (1 : ZMod r) = ↑(skip r) := by simpa using expand_nat (r:=r) 1

lemma expand_add (a b : ZMod r) : expand (a+b) = expand a + expand b := by
  have e : ((a.val+b.val : ℕ) : ZMod r) = a+b := by simp
  rw [←e,expand_nat,add_mul,Nat.cast_add]
  rfl

lemma expand_ne {a : ZMod r} (e : a ≠ 0) : expand a ≠ 0 := by
  have b : a.val * skip r < 2 * period r := by
    rw [←period_eq]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt a) (skip_pos _)
  have p := Nat.mul_pos (Nat.pos_of_ne_zero (show a.val ≠ 0 by simpa using e)) (skip_pos r)
  intro t
  have g := congrArg ZMod.val t
  rw [expand,ZMod.val_natCast,Nat.mod_eq_of_lt b,ZMod.val_zero] at g
  omega

variable (q : Order N r)

def deck (q : Order N r) (a : ZMod r) := turn q.fine (expand a)

lemma deck_zero : deck q 0 = ContinuousMap.id _ := by rw [deck,expand_zero,turn_zero]

lemma deck_add (a b : ZMod r) : deck q (a+b) = (deck q a).comp (deck q b) := by
  rw [deck,expand_add,turn_add]
  rfl

lemma deck_free (a : ZMod r) (x : Sphere N) (e : deck q a x = x) : a = 0 :=
  by_contra fun t => expand_ne t (turn_free q.fine _ _ e)

def stepShift (q : Order N r) (a : ZMod r) :
    Sc A (Sphere N) m →ₗ[A] Sc A (Sphere N) m := push (deck q a)

def deckSum (q : Order N r) : Sc A (Sphere N) m →ₗ[A] Sc A (Sphere N) m :=
  ∑ a : ZMod r, stepShift q a

def stepDiff (q : Order N r) : Sc A (Sphere N) m →ₗ[A] Sc A (Sphere N) m :=
  stepShift q 1 - LinearMap.id

def packet (q : Order N r) (z : Sc A (Sphere N) n) :=
  sweep q.fine z (skip r)

end CyclicBar.Geo
