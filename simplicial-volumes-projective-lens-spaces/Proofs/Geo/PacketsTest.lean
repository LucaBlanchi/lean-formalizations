module

public import Proofs.Geo.Volume

/-! A family of disjoint signed carry products over arbitrary coefficient rings. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

variable [NeZero m]

def tile (e : Bool) (a b : ZMod m) : A := (digit a b : A) - if e then 1 else 0

def front (e : Bool) (f : Word (ZMod m) → A) : Word (ZMod m) → A
  | a::b::w => tile e a b * f w
  | _ => 0

def tests : {k : ℕ} → (Fin k → Bool) → Word (ZMod m) → A
  | 0,_,a::_ => a.val
  | 0,_,[] => 0
  | k+1,e,w => front (e 0) (tests (k:=k) (e ∘ Fin.succ)) w

lemma tile_add (e : Bool) (a b d : ZMod m) :
    tile (A:=A) e a b + tile e (a+b) d = tile e a (b+d) + tile e b d := by
  have ha := add_digit a b
  have hb := add_digit b d
  have hc := add_digit (a+b) d
  have hd := add_digit a (b+d)
  rw [add_assoc] at hc
  have h : m * (digit a b + digit (a+b) d) = m * (digit a (b+d) + digit b d) := by
    rw [mul_add,mul_add]; omega
  have t := congrArg (Nat.cast : ℕ → A) (Nat.eq_of_mul_eq_mul_left (NeZero.pos m) h)
  simp only [Nat.cast_add] at t
  unfold tile
  linear_combination t

omit [NeZero m] in lemma signedRest_mul (f : Word (ZMod m) → A) (x : A) (w : Word (ZMod m)) :
    signedRest (fun v => x * f v) w = x * signedRest f w := by
  induction w generalizing f with
  | nil => simp [signedRest]
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w => simp only [signedRest,ih (fun v => f (a::v)),mul_sub]

lemma signed_front (a b d : ZMod m) (w : Word (ZMod m)) (e : Bool)
    (f : Word (ZMod m) → A) :
    signed (front e f) (a::b::d::w) = tile e a b * signed f (d::w) := by
  simp only [signed,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.tail_cons,signedRest,front]
  rw [signedRest_mul]
  linear_combination - f w * tile_add (A:=A) e a b d

lemma tests_closed (e : Fin k → Bool) (w : Word (ZMod m)) (q : w.length = 2*k+2) :
    (m:A) ∣ signed (tests e) w := by
  induction k generalizing w with
  | zero =>
    rcases w with _|⟨a,_|⟨b,_|⟨d,w⟩⟩⟩ <;> simp at q
    refine ⟨digit a b,?_⟩
    simp [-ZMod.natCast_val,signed,tests,signedRest]
    have t := congrArg (Nat.cast : ℕ → A) (add_digit a b)
    push_cast at t
    linear_combination - t
  | succ k ih =>
    rcases w with _|⟨a,_|⟨b,_|⟨d,w⟩⟩⟩ <;> simp at q
    rw [show (tests e : Word (ZMod m) → A) = front (e 0) (tests (e ∘ Fin.succ)) from
      funext fun _ => tests.eq_3 _ _ _,signed_front]
    exact dvd_mul_of_dvd_right (ih _ _ (by simp;omega)) _

omit [NeZero m] in lemma tests_unique (e u : Fin k → Bool) (w : Word (ZMod m))
    (p : tests (A:=A) e w ≠ 0) (q : tests (A:=A) u w ≠ 0) : e = u := by
  induction k generalizing w with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp [tests,front] at p q
    have t := ih _ _ _ (right_ne_zero_of_mul p) (right_ne_zero_of_mul q)
    funext i
    refine Fin.cases ?_ (fun j => congrFun t j) i
    cases h₁ : e 0 <;> cases h₂ : u 0 <;> try rfl
    all_goals
      by_cases h : m ≤ a.val + b.val <;> simp [tile,digit,h,h₁,h₂] at p q

omit [NeZero m] in lemma tests_map {B : Type} [CommRing B] (φ : A →+* B) (e : Fin k → Bool) (w : Word (ZMod m)) :
    φ (tests e w) = tests e w := by
  induction k generalizing w with
  | zero => cases w <;> simp [-ZMod.natCast_val,tests]
  | succ k ih =>
    cases v : e 0 <;> rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp [tests,front,ih,tile,v]

lemma tests_two (hm : 2 ∣ m) (e : Fin k → Bool) (z : Chain (ZMod m))
    (u : Uniform z (2*k+1)) (hz : CyclicBar.Cycle z) :
    CyclicBar.eval z (tests e) = CyclicBar.eval z (oddTest k) := by
  induction k generalizing z with
  | zero =>
    apply eval_congr
    intro w _
    cases w <;> rfl
  | succ k ih =>
    rw [oddTest,←eval_cut]
    cases t : e 0
    · have h : (tests e : Word (ZMod m) → F) = prepend carry (tests (e ∘ Fin.succ)) := by
        funext w
        rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp [tests,t,front,tile,cast_digit,prepend]
      rw [h,←eval_cut]
      exact ih _ _ (uniform_cut _ u) (cycle_cut hz u carry_cocycle)
    · have h : (tests e : Word (ZMod m) → F) =
          prepend (fun a b => carry a b + 1) (tests (e ∘ Fin.succ)) := by
        funext w
        rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp [tests,t,front,tile,cast_digit,prepend,CharTwo.sub_eq_add]
      rw [h,←eval_cut,←pair_transfer (n:=2*k+1) hz u _ (odd_closed hm k)]
      exact ih _ _ (uniform_cut _ u) (cycle_cut hz u (TwoClosed.other carry_cocycle))

end CyclicBar.Geo
