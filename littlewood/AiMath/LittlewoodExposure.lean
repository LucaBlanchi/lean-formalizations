module

public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators
/-- A depth-m adaptive reveal tree. Each node represents two fresh fair bits;
the tests and activity may depend on the complete past. -/
inductive Exposure : ℕ → Type
  | leaf (accepted : Bool) : Exposure 0
  | node {m : ℕ} (active : Bool) (passes : Finset (Fin 4))
      (children : Fin 4 → Exposure m) : Exposure (m+1)

def Valid : {m : ℕ} → Exposure m → Prop
  | _, .leaf _ => True
  | _, .node a ps ch => (a = true → ps.card ≤ 2) ∧ ∀ i, Valid (ch i)

/-- Sum of 2^(number of active nodes) over accepted paths. -/
def weighted : {m : ℕ} → Exposure m → ℕ
  | _, .leaf b => if b then 1 else 0
  | _, .node a ps ch => (if a then 2 else 1) * ∑ i ∈ ps, weighted (ch i)

theorem weighted_le {m : ℕ} (t : Exposure m) (hv : Valid t) :
    weighted t ≤ 4^m := by
  induction t with
  | leaf b => cases b <;> simp [weighted]
  | @node m a ps ch ih =>
    obtain ⟨hcard, hch⟩ := hv
    have hs : (∑ i ∈ ps, weighted (ch i)) ≤ ps.card * 4^m := by
      calc
        _ ≤ ∑ i ∈ ps, 4^m := Finset.sum_le_sum (fun i _ => ih i (hch i))
        _ = _ := by simp
    have hc : ps.card ≤ 4 := by
      calc
        _ ≤ Fintype.card (Fin 4) := Finset.card_le_univ ps
        _ = 4 := rfl
    cases a with
    | false =>
      simp only [weighted, Bool.false_eq_true, reduceIte, one_mul]
      calc
        _ ≤ ps.card * 4^m := hs
        _ ≤ 4 * 4^m := Nat.mul_le_mul_right _ hc
        _ = 4^(m+1) := by rw [pow_succ]; omega
    | true =>
      simp only [weighted, reduceIte]
      calc
        _ ≤ 2 * (ps.card * 4^m) := Nat.mul_le_mul_left 2 hs
        _ ≤ 2 * (2 * 4^m) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (hcard rfl))
        _ = 4^(m+1) := by rw [pow_succ]; omega
/-- Accepted paths recording their number of active steps. -/
noncomputable def paths : {m : ℕ} → Exposure m → List ℕ
  | _, .leaf b => if b then [0] else []
  | _, .node a ps ch => ps.toList.flatMap fun i =>
      (paths (ch i)).map (fun r => r + if a then 1 else 0)

/-- Finite Markov bound underlying the supermartingale argument. -/
theorem weighted_tail (xs : List ℕ) (r : ℕ) :
    2^r * (xs.filter (fun k => r ≤ k)).length ≤
      (xs.map (fun k => 2^k)).sum := by
  induction xs with
  | nil => simp
  | cons k ks ih =>
    by_cases h : r ≤ k
    · have hp : 2^r ≤ 2^k := Nat.pow_le_pow_right (by omega) h
      simpa [h, Nat.mul_add, Nat.add_comm] using Nat.add_le_add ih hp
    · simpa [h] using ih.trans (Nat.le_add_left _ (2^k))
lemma sum_flat {α : Type*} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map (fun i => (f i).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

theorem paths_weight_eq {m : ℕ} (t : Exposure m) :
    ((paths t).map (fun r => 2^r)).sum = weighted t := by
  induction t with
  | leaf b => cases b <;> simp [paths, weighted]
  | @node m a ps ch ih =>
    cases a <;> simp [paths, weighted, List.map_flatMap, sum_flat,
      List.map_map, Function.comp_def, pow_succ, List.sum_map_mul_left, ih,
      Finset.mul_sum, Nat.mul_comm]

/-- The probability of acceptance and at least r active steps is at most
2^(-r): its numerator times 2^r is bounded by the sample-space size 4^m. -/
theorem adaptive_tail {m : ℕ} (t : Exposure m) (hv : Valid t) (r : ℕ) :
    2^r * ((paths t).filter (fun k => r ≤ k)).length ≤ 4^m := by
  calc
    _ ≤ ((paths t).map (fun k => 2^k)).sum := weighted_tail _ _
    _ = weighted t := paths_weight_eq t
    _ ≤ 4^m := weighted_le t hv
#print axioms weighted_le
#print axioms weighted_tail
#print axioms adaptive_tail
end AiMath.Littlewood
