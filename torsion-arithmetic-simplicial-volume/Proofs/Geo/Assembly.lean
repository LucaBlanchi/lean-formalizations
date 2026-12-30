module

public import Proofs.Geo.Transport

/-! Building product families from individual factors. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u} } {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u} } {Z : SSet.{v}}

/-- A factor supplies maps of fixed degree, compatible lifts of simplices
and mod-p homology growth at retained primes. -/
def Factor (D : I → ℕ) (i : I) {X : (I → ℕ) → SSet.{u} }
    (z : ∀ d, Chains ℤ (X d) m) :=
  (∀ d, Generator (z d)) ∧ SheetsOf z (fun d => d i + 1) ∧ FixedSource z (D i:ℤ) ∧
  ∀ (d : I → ℕ) (p : ℕ), ∀ [Fact p.Prime], p ∣ D i →
    ∃ j ≤ m, d i + 1 ≤ Module.finrank (ZMod p) (homology (ZMod p) (⊥ : (X d).Subcomplex) j)

/-- The indicated family of classes is formed by iterated external products
of disjoint factors in any order and parenthesization. -/
inductive Assembly (D : I → ℕ) : ∀ {m : ℕ} {X : (I → ℕ) → SSet.{u} },
    (∀ d, Chains ℤ (X d) m) → Finset I → Prop where
| leaf : ∀ {m : ℕ} {X : (I → ℕ) → SSet.{u} } {z : ∀ d, Chains ℤ (X d) m}
      (i : I) (_h : Factor D i z), Assembly D z (singleton i)
| node : ∀ {m n : ℕ} {X Y : (I → ℕ) → SSet.{u} }
      {z : ∀ d, Chains ℤ (X d) m} {w : ∀ d, Chains ℤ (Y d) n} {S T : Finset I}
      (_e : Disjoint S T) (_l : Assembly D z S) (_r : Assembly D w T),
      Assembly D (X:=fun d => pair (X d) (Y d)) (fun d => cross (m+n) (z d) (w d)) (S ∪ T)

def rate (D d : I → ℕ) (p : ℕ) (S : Finset I) := ∏ i ∈ S, if p ∣ D i then d i + 1 else 1

def index (D : I → ℕ) (p : ℕ) (S : Finset I) := ∏ i ∈ S, if p ∣ D i then 1 else D i

variable {D : I → ℕ} {S : Finset I} {V : (I → ℕ) → SSet.{u} }
  {z : ∀ d, Chains ℤ (V d) m}

omit [Fintype I] in
lemma Assembly.closed (h : Assembly D z S) : ∀ d, RelativeCycle ⊥ (z d) := by
  induction h with
  | leaf _ h => exact fun d => (h.1 d).1
  | node _ _ _ l r => exact fun d => cross_closed rfl (l d) (r d)

omit [Fact p.Prime] in
lemma Paired.point [Nonempty (X _⦋0⦌)] : Paired p X 0 1 := by
  let i := Classical.arbitrary (X _⦋0⦌)
  refine ⟨fun _ _ => 1,fun _ => unit i,fun _ => ⟨?_,?_,?_⟩,?_⟩
  · intro j
    simp [sum_range_succ]
  · intro n x a h s t l
    exact (l.ne (@Subsingleton.elim (Fin 1) inferInstance _ _)).elim
  · exact ⟨0,by rw [diff_zero,smul_zero]⟩
  intro i j
  rw [read_unit,ite_eq_left (Subsingleton.elim _ _)]

end External

end CapVolume
