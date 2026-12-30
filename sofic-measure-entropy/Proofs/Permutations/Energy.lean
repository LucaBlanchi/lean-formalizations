module
public import Proofs.Permutations.Median

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}
open Equiv
variable {a b : Perm V}

def E (a : Perm V) (f : V → ℝ) := ∑ v, (f v - f (a v))^2

theorem pointwise (x y : ℝ) :
    256 * |x^2-y^2| ≤ (x^2+y^2)/8 + 262144 * (x-y)^2 := by
  rcases le_total (x^2-y^2) 0 with h|h
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (x+y+2048*(x-y)),sq_nonneg (x-y)]
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (x+y-2048*(x-y)),sq_nonneg (x-y)]

theorem edge_sum (a : Perm V) (g : V → ℝ) :
    256 * ∑ v, |g v^2 - g (a v)^2| ≤ (∑ v, g v ^ 2)/4 + 262144 * E a g := by
  have he := sum_le_sum (s := (univ : Finset V))
    fun v _ => pointwise (g v) (g (a v))
  simp only [div_eq_mul_inv, sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at he
  rw [
    Equiv.sum_comp a (fun i => (g i)^2)] at he
  unfold E
  linarith

theorem half (he : expands (fun _ => ()) a b 256) {u : V → ℝ}
    (h : 2 * (univ.filter (fun v => u v ≠ 0)).card ≤ Fintype.card V) :
    ∑ v, (u v)^2 ≤ 524288 * (E a u + E b u) := by
  have hh : posSet (fun v => (u v)^2) ⊆ univ.filter (fun v => u v ≠ 0) := by
    intro v hv
    have hh : 0 < (u v)^2 := (pos_iff (u := fun v => (u v)^2)).mp hv
    exact mem_filter.mpr ⟨mem_univ _,fun h0 => by simp [h0] at hh⟩
  have hc := coarea he (u := fun v => (u v)^2) (fun _ => sq_nonneg _)
    ((Nat.mul_le_mul_left 2 (card_le_card hh)).trans h)
  rw [variation, sum_add_distrib, mul_add] at hc
  linarith only [hc,edge_sum a u,edge_sum b u]

end SoficEntropy.Permutations
