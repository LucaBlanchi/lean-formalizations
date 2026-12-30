module

public import Proofs.Geo.Presentation

/-! Complementary cuts at every prime and every precision. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : Finset ι} {v : ι → A} {w : ι → Word (ZMod r)}

def flag : Word (ZMod r) → Bool
  | a::b::_ => decide (a.val+b.val < r)
  | _ => false

def part (s : Finset ι) (w : ι → Word (ZMod r)) (e : Bool) :=
  s.filter fun i => flag (w i) = e

def tails (w : ι → Word (ZMod r)) : ι → Word (ZMod r) := fun i => (w i).drop 2

def polarity (A : Type) [CommRing A] (e : Bool) : A := if e then -1 else 1

lemma polarity_sq (e : Bool) (x : A) : polarity A e * (polarity A e * x) = x := by
  cases e <;> simp [polarity]

omit [NeZero r] in lemma front_value (e : Bool) (f : Word (ZMod r) → A) (a b : ZMod r) (z : Word (ZMod r)) :
    front e f (a::b::z) =
      if flag (a::b::z) = e then polarity A e * f z else 0 := by
  cases e <;> by_cases q : a.val+b.val < r
  all_goals first | simp [front,flag,tile,digit,polarity,q,q.not_ge] |
    simp [front,flag,tile,digit,polarity,q,not_lt.mp q]

omit [NeZero r] in lemma cut_data (h : Presented s v w (k+1)) (e : Bool) (f : Word (ZMod r) → A) :
    dataValue (part s w e) v (tails w) f = polarity A e * dataValue s v w (front e f) := by
  rw [dataValue,dataValue,part,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i hi
  have t := h.degree _ hi
  simp only [tails]
  generalize w i = z at *
  rcases z with _|⟨a,_|⟨b,z⟩⟩ <;> simp at t
  rw [front_value]
  split <;> simp [mul_left_comm (polarity A e),polarity_sq]

lemma Presented.cut (h : Presented s v w (k+1)) (l : Local A p) (d : p ∣ r) (e : Bool) :
    Presented (part s w e) v (tails w) k := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have t := h.degree _ (mem_filter.mp hi).1
    simp [tails,t]
    omega
  · intro f
    rw [cut_data h,←mul_zero (polarity A e)]
    congr 1
    refine Eq.trans ?_ (h.closed (front e f))
    apply sum_congr rfl
    intro i hi
    have t := h.degree _ hi
    generalize w i = z at *
    rcases z with _|⟨a,_|⟨b,_|⟨c,z⟩⟩⟩ <;> simp at t
    rw [signed_front,front]
  let g : Fin (k+1) → Bool := Fin.cons e (fun _ : Fin k => false)
  have f : (tests (A:=A) (m:=r) g) = front e (tests (fun _ : Fin k => false)) := by
    funext z
    simp [tests,g,Function.comp_def]
  rw [cut_data h,←f]
  exact IsUnit.mul (by cases e <;> simp [polarity]) (h.every l d g)

omit [NeZero r] in lemma part_sum {D : Type} [AddCommMonoid D] (s : Finset ι) (w : ι → Word (ZMod r))
    (f : ι → D) :
    ∑ i ∈ part s w false, f i + ∑ i ∈ part s w true, f i = ∑ i ∈ s, f i := by
  simpa only [part,Bool.not_eq_false] using sum_filter_add_sum_filter_not s
    (fun i => flag (w i) = false) f

omit [NeZero r] in lemma part_card (s : Finset ι) (w : ι → Word (ZMod r)) :
    (part s w false).card + (part s w true).card = s.card := by
  simpa using part_sum s w (fun _ => (1:ℕ))

end CyclicBar.Geo
