module

public import Proofs.Geo.Descent

/-! Explicit generators of the singular top homology of lens spaces. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

lemma allowed_odd (k r : ℕ) : Order (2*k+2) r := Or.inl ⟨k+1, Nat.two_mul (k+1)⟩
lemma antipodal (N : ℕ) : Allowed N 1 := Or.inr rfl

lemma order_two (N : ℕ) : Order N 2 := Or.inr rfl

abbrev Odd (r : ℕ) [NeZero r] (k : ℕ) := Lens (allowed_odd k r)
abbrev EvenRP (k : ℕ) := Lens (order_two (2*k+1))

def lower (r : ℕ) [NeZero r] (k : ℕ) : Sc A (Sphere (2*k+2)) (2*k+2) :=
  sector (allowed_odd k r) (by omega : 2*k+1 < 2*k+2)

def oddClass (r : ℕ) [NeZero r] (k : ℕ) : Sc A (Odd r k) (2*k+2) :=
  push (πL (allowed_odd k r)) (lower r k)

def evenClass (k : ℕ) : Sc (ZMod 2) (EvenRP k) (2*k+1) :=
  push (πL (order_two (2*k+1)))
    ((apex (by omega : 2*k < 2*k+1)).cone (globe (antipodal _) k))

lemma globe_full (k r : ℕ) [NeZero r] :
    Stage Set.univ (deckSum (allowed_odd k r) (lower (A:=A) r k)) := by
  have t := globe_stage (A:=A) (allowed_odd k r).fine (by omega : 2*(k+1) ≤ 2*k+2)
  rw [live_all (by omega : 2*k+2 = 2*(k+1)),←sector_sum (allowed_odd k r) (by omega : 2*k+1 < 2*k+2)] at t
  exact t

lemma odd_basis (r : ℕ) [NeZero r] (k : ℕ) :
    Basis Set.univ (oddClass (A:=A) r k) := by
  apply (arc_tower (A:=A) (allowed_odd k r)
    (by omega : 2*k+1 < 2*k+2)).descend (globe_full _ _) rfl rfl
  change bd _ = 0
  rw [bd_push,sector_bd,push_stepDiff]

lemma odd_cheap (k : ℕ) : Cheap (oddClass (A:=A) 2 k) (2^k) := by
  rw [oddClass,lower,sector,packet,show skip 2 = 1 from rfl,sweep,sum_range_succ,sum_range_zero,
    zero_add,Nat.cast_zero,shift_zero]
  exact (((globe_cheap (allowed_odd k 2).fine (by omega : 2*k ≤ 2*k+2)).cone _).push _ |>.cone _).push _

lemma deckSum_two (z : Sc A (Sphere N) n) :
    deckSum (order_two N) z = total (antipodal N) z := by
  have t := sum_packet (order_two N) z
  rw [packet,show skip 2 = 1 from rfl,sweep,sum_range_succ,sum_range_zero,zero_add,
    Nat.cast_zero,shift_zero] at t
  exact t

lemma stepDiff_two (z : Sc A (Sphere N) n) :
    stepDiff (order_two N) z = diff (antipodal N) z := by
  rw [stepDiff_eq,stepShift,deck,expand_one,show skip 2 = 1 from rfl,Nat.cast_one]
  rfl

lemma binary_neg (w : Sc (ZMod 2) X n) : -w = w := by
  rw [←neg_one_smul (ZMod 2),show (-1:ZMod 2) = 1 by decide,one_smul]

lemma binary_sum (w : Sc (ZMod 2) (Sphere N) n) :
    total (antipodal N) w = w - shift (antipodal N) 1 w := by
  rw [total_range]
  conv_lhs => arg 1; change range 2
  rw [sum_range_succ,sum_range_succ,sum_range_zero,
    zero_add,Nat.cast_zero,Nat.cast_one,shift_zero,sub_eq_add_neg,binary_neg]

lemma binary_eq (N n : ℕ) : total (A:=ZMod 2) (m:=n) (antipodal N) = diff (antipodal N) := by
  apply LinearMap.ext
  intro x
  rw [binary_sum,diff_eq,sub_eq_add_neg,sub_eq_add_neg,binary_neg,binary_neg,add_comm]

lemma deck_binary (N n : ℕ) :
    deckSum (A:=ZMod 2) (m:=n) (order_two N) = stepDiff (order_two N) := by
  apply LinearMap.ext
  intro z
  rw [deckSum_two,stepDiff_two,binary_eq]

lemma even_basis (k : ℕ) (hk : k ≠ 0) : Basis Set.univ (evenClass k) := by
  let h := antipodal (2*k+1)
  have e := (globe_stage (A:=ZMod 2) h (by omega : 2*k ≤ 2*k+1)).half
    (by omega : 2*k < 2*k+1) (globe_first _ _) (globe_inv h _)
  simp only [Nat.cast_one] at e
  rw [half_all rfl,←binary_sum] at e
  rw [←deckSum_two] at e
  apply (cone_tower (A:=ZMod 2) (order_two _) (by omega : 2*k < 2*k+1)).descend e
    (deck_binary _ _) (deck_binary _ _)
  change bd (push (πL (order_two (2*k+1))) ((apex (by omega : 2*k < 2*k+1)).cone
    (globe (A:=ZMod 2) h k))) = 0
  rw [bd_push,apex_bd _ (globe_first h _) (globe_stage _ (by omega)).basis.2.1]
  cases k with
  | zero => exact False.elim (by contradiction)
  | succ k =>
    rw [globe_succ _ (by omega : 2*k+1 < 2*(k+1)+1),←deckSum_two,deck_binary,push_stepDiff]

lemma even_cheap (k : ℕ) : Cheap (evenClass k) (2^k) :=
  ((globe_cheap (antipodal (2*k+1)) (by omega : 2*k ≤ 2*k+1)).cone _).push _

end CyclicBar.Geo
