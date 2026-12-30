module
public import Proofs.Permutations.Energy

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}
open Equiv
variable {a b : Perm V}

theorem energy_cut (a : Perm V) (f : V → ℝ) (c : ℝ) :
    E a (cut f c) ≤ E a f := by
  refine sum_le_sum fun v _ => ?_
  have h : |cut f c v - cut f c (a v)| ≤ |f v-f (a v)| := shrink
  exact sq_le_sq.mpr h

theorem centered (he : expands (fun _ => ()) a b 256) (f : V → ℝ) :
    ∃ c : ℝ, ∑ v, (f v-c)^2 ≤ 1048576 * (E a f + E b f) := by
  obtain ⟨c,hp,hn⟩ := median f
  let g := fun v => -f v
  have ep : univ.filter (fun v => cut f c v ≠ 0) ⊆ univ.filter (fun v => c < f v) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ?_⟩
    exact fun h => (mem_filter.mp hv).2 (max_eq_right (sub_nonpos.mpr h))
  have en : univ.filter (fun v => cut g (-c) v ≠ 0) ⊆ univ.filter (fun v => f v < c) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ?_⟩
    exact fun h => (mem_filter.mp hv).2 (max_eq_right (sub_nonpos.mpr (neg_le_neg h)))
  have hp' := half he ((Nat.mul_le_mul_left 2 (card_le_card ep)).trans hp)
  have hn' := half he ((Nat.mul_le_mul_left 2 (card_le_card en)).trans hn)
  have hEq (u : Perm V) : E u g = E u f := by
    refine sum_congr rfl fun v _ => ?_
    dsimp [g];ring
  have eq (v : V) : (f v-c)^2 = (cut f c v)^2 + (cut g (-c) v)^2 := by
    simp only [cut,g]
    rcases le_total c (f v) with h|h
    · rw [max_eq_left (by linarith : 0 ≤ f v - c),
          max_eq_right (by linarith : -f v - -c ≤ 0)];ring
    · rw [max_eq_right (by linarith : f v - c ≤ 0),
          max_eq_left (by linarith : 0 ≤ -f v - -c)];ring
  refine ⟨c,?_⟩
  simp_rw [eq]
  rw [sum_add_distrib]
  linarith only [hp',hn', energy_cut a f c,energy_cut b f c,
    energy_cut a g (-c), energy_cut b g (-c),hEq a,hEq b]

end SoficEntropy.Permutations
