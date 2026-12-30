module
public import Proofs.Permutations.Estimate

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}

open Equiv
variable {m : ℕ}

theorem individual (s : Finset V) (hj : 0 < s.card) (hj' : 2*s.card ≤ Fintype.card V)
    (hm : m^4 ≤ Fintype.card V) :
    (Fintype.card V).choose s.card * ((m:ℝ) * (failing s).card) ≤
    (8/9:ℝ)^s.card * (Fintype.card (Perm V) : ℝ)^2 := by
  let a := (Fintype.card V).choose (s.card / 256)
  let b := (Fintype.card V).choose s.card
  let c := (hit s s).card
  have hc : ((failing s).card : ℝ) ≤ ((a:ℝ)^2 * c)^2 := by
    exact_mod_cast fail_count s hj'
  rw [← fiber s]
  push_cast
  calc
    _ ≤ (b:ℝ) * (m * ((a:ℝ)^2 * c)^2) := by gcongr
    _ = (m * (a:ℝ)^4) * (b * (c:ℝ)^2) := by ring
    _ ≤ ((8/9:ℝ)^s.card * b) * (b * (c:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (weight hj hj' hm) (by positivity)
    _ = _ := by dsimp [b,c]; ring

def failAt (V : Type) [Fintype V] (j : ℕ) :=
  ((univ : Finset V).powersetCard j).biUnion failing

theorem at_size (hj : 0 < j) (hj' : 2*j ≤ Fintype.card V)
    (hm : m^4 ≤ Fintype.card V) :
    (m:ℝ) * (failAt V j).card ≤ (8/9:ℝ)^j * (Fintype.card (Perm V) : ℝ)^2 := by
  let T := (univ : Finset V).powersetCard j
  have ht : T.card = (Fintype.card V).choose j := by simp [T,card_powersetCard]
  have hp : 0 < (T.card : ℝ) := by
    rw [ht]
    exact_mod_cast Nat.choose_pos (show j ≤ Fintype.card V by omega)
  have hh : ((failAt V j).card : ℝ) ≤ ∑ s ∈ T, ((failing s).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := T) (t := failing))
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) hp.le) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  have rhs (x : ℝ) : (T.card : ℝ) * x = ∑ _s ∈ T, x := by simp
  rw [rhs]
  refine sum_le_sum ?_
  intro s hs
  have hs' := (mem_powersetCard.mp hs).2
  rw [ht,← hs']
  exact individual s (by omega) (by omega) hm

end SoficEntropy.Permutations
