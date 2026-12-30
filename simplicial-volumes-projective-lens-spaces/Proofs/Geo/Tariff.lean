module

public import Proofs.Geo.Growth

/-! Integral cost scales for finite coefficient rings. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

structure Tariff (A : Type) [CommRing A] where
  pay : A → ℕ
  zero : pay 0 = 0
  pos : ∀ a, a ≠ 0 → 0 < pay a
  add : ∀ a b, pay (a+b) ≤ pay a + pay b

def tally (f : A → ℕ) (z : Sc A X n) := ∑ x ∈ z.support, f (z x)

def tariffVolume (f : A → ℕ) (r : ℕ) [NeZero r] (k : ℕ) :=
  sInf {t : ℕ | ∃ z : Sc A (Odd r k) (2*k+2), Basis Set.univ z ∧ tally f z = t}

def counting (A : Type) [CommRing A] : Tariff A where
  pay a := if a = 0 then 0 else 1
  zero := by simp
  pos a e := by simp [e]
  add a b := by
    by_cases h : a = 0
    · simp [h]
    simp only [ite_eq_right h]
    split <;> omega

lemma counting_eq (z : Sc A X n) : tally (counting A).pay z = z.support.card := by
  calc
    _ = ∑ _x ∈ z.support, (1:ℕ) := sum_congr rfl fun x h =>
      ite_eq_right (Finsupp.mem_support_iff.mp h)
    _ = _ := by simp

lemma counting_volume (A : Type) [CommRing A] (r : ℕ) [NeZero r] (k : ℕ) :
    tariffVolume (counting A).pay r k = sv A r k := by
  simp only [tariffVolume,sv,supportVolume,counting_eq]

namespace Tariff

variable (f : Tariff A)

lemma tallies (z : Sc A X n) (s : Finset (Sing X n)) (h : z.support ⊆ s) :
    tally f.pay z = ∑ x ∈ s, f.pay (z x) :=
  sum_subset h fun i _ q => by rw [Finsupp.notMem_support_iff.mp q,f.zero]

lemma low (z : Sc A X n) : z.support.card ≤ tally f.pay z := by
  calc
    _ = ∑ _x ∈ z.support, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun _ h => f.pos _ (Finsupp.mem_support_iff.mp h)

lemma high (z : Sc A X n) {t : ℕ} (h : ∀ a, f.pay a ≤ t) :
    tally f.pay z ≤ z.support.card * t :=
  (sum_le_sum (s:=z.support) fun i _ => h (z i)).trans_eq (by simp)

lemma total_add (z y : Sc A X n) :
    tally f.pay (z+y) ≤ tally f.pay z + tally f.pay y := by
  rw [f.tallies _ _ Finsupp.support_add,f.tallies z _ subset_union_left,
    f.tallies y _ subset_union_right,←sum_add_distrib]
  exact sum_le_sum fun i _ => f.add _ _

lemma total_sum (s : Finset ι) (g : ι → Sc A X n) :
    tally f.pay (∑ i ∈ s, g i) ≤ ∑ i ∈ s, tally f.pay (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [tally]
  | insert i s e ih =>
    rw [sum_insert e,sum_insert e]
    exact (f.total_add _ _).trans (add_le_add le_rfl ih)

lemma total_cell (x : Sing X n) (a : A) : tally f.pay (a • cell x) = f.pay a := by
  by_cases e : a = 0
  · simp [tally,e,f.zero]
  simp [tally,cell,Finsupp.support_single _ e]

lemma total_render (s : Finset ι) (v : ι → A) (w : ι → Word (ZMod r)) (k : ℕ) :
    tally f.pay (render k s v w) ≤ ∑ i ∈ s, f.pay (v i) := by
  apply (f.total_sum _ _).trans
  apply sum_le_sum
  intro i _
  unfold put
  split
  · exact (f.total_cell _ _).le
  simp [tally]

end Tariff

lemma tariff_le (f : A → ℕ) {c : Sc A (Odd r k) (2*k+2)} (g : Basis Set.univ c) :
    tariffVolume f r k ≤ tally f c := Nat.sInf_le (show tally f c ∈
      {t | ∃ z : Sc A (Odd r k) (2*k+2), Basis Set.univ z ∧ tally f z = t} from ⟨_,g,rfl⟩)

lemma tariff_min (f : A → ℕ) (r : ℕ) [NeZero r] (k : ℕ) :
    ∃ c : Sc A (Odd r k) (2*k+2), Basis Set.univ c ∧ tally f c = tariffVolume f r k := by
  let S := {t | ∃ z : Sc A (Odd r k) (2*k+2), Basis Set.univ z ∧ tally f z = t}
  have t : S.Nonempty := ⟨_,_,odd_basis r k,rfl⟩
  exact Nat.sInf_mem t

end CyclicBar.Geo
