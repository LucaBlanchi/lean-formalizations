module

public import Proofs.Geo.Slices

/-! Iteration gives the dimension comparison for supports and for integral p-adic norms. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma slice_card (l : Local A p) (d : p ∣ r) (j : ℕ)
    (u : ∀ c : Sc A (Odd r j) (2*j+2), Basis Set.univ c → n ≤ c.support.card)
    (k : ℕ) (c : Sc A (Odd r (j+k)) (2*(j+k)+2)) (g : Basis Set.univ c) :
    2^k*n ≤ c.support.card := by
  induction k with
  | zero => rw [pow_zero,one_mul]; exact u c g
  | succ k ih =>
    have h := Presented.of_basis l d g
    have t (e : Bool) : 2^k*n ≤ (part c.support read e).card :=
      (ih _ ((h.cut l d e).basis l d)).trans (render_card _ _ _ _)
    rw [←part_card c.support read,pow_succ',mul_assoc,two_mul]
    exact add_le_add (t false) (t true)

lemma support_positive (l : Local A p) (d : p ∣ r) (c : Sc A (Odd r k) (2*k+2))
    (g : Basis Set.univ c) : 1 ≤ c.support.card := by
  have t := (l.unit d g (fun _ => false)).map l.ρ
  by_contra v
  have e : c = 0 := Finsupp.support_eq_empty.mp (card_eq_zero.mp (by omega))
  rw [e,map_zero,map_zero] at t
  exact t.ne_zero rfl

lemma support_min (l : Local A p) (d : p ∣ r) (c : Sc A (Odd r k) (2*k+2))
    (g : Basis Set.univ c) : 2^k ≤ c.support.card := by
  have q := slice_card l d 0 (support_positive l d) k
  rw [zero_add] at q
  simpa using q c g

lemma slice_size (d : p ∣ r) (j : ℕ) {b : ℝ}
    (u : ∀ c : Sc ℤ_[p] (Odd r j) (2*j+2), Basis Set.univ c → b ≤ size c)
    (k : ℕ) (c : Sc ℤ_[p] (Odd r (j+k)) (2*(j+k)+2)) (g : Basis Set.univ c) :
    2^k*b ≤ size c := by
  induction k with
  | zero => rw [pow_zero,one_mul]; exact u c g
  | succ k ih =>
    have h := Presented.of_basis (padic p) d g
    have t (e : Bool) : 2^k*b ≤ ∑ x ∈ part c.support read e, ‖c x‖ :=
      (ih _ ((h.cut (padic p) d e).basis (padic p) d)).trans (render_size _ _ _ _)
    rw [size,←part_sum c.support read (fun x => ‖c x‖),pow_succ',mul_assoc,two_mul]
    exact add_le_add (t false) (t true)

lemma slice_three (l : Local A p) (d : p ∣ r)
    (u : ∀ c : Sc A (Odd r 1) 4, Basis Set.univ c → n ≤ c.support.card)
    (k : ℕ) (c : Sc A (Odd r (k+1)) (2*(k+1)+2)) (g : Basis Set.univ c) :
    2^k*n ≤ c.support.card := by
  have t := slice_card l d 1 u k
  rw [add_comm 1 k] at t
  exact t _ g

lemma slice_three_size (d : p ∣ r) {b : ℝ}
    (u : ∀ c : Sc ℤ_[p] (Odd r 1) 4, Basis Set.univ c → b ≤ size c)
    (k : ℕ) (c : Sc ℤ_[p] (Odd r (k+1)) (2*(k+1)+2)) (g : Basis Set.univ c) :
    2^k*b ≤ size c := by
  have t := slice_size d 1 u k
  rw [add_comm 1 k] at t
  exact t _ g

end CyclicBar.Geo
