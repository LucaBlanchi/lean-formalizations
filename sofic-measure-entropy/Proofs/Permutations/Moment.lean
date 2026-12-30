module
public import Proofs.Permutations.Centered

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}
open Equiv
variable {a b : Perm V}

def av (f : V → ℝ) : ℝ := (∑ v, f v) / Fintype.card V

theorem finite_gap (he : expands (fun _ => ()) a b 256) (f : V → ℝ) :
    av (fun v => (f v)^2) - (av f)^2 ≤ 1048576 *
    (av (fun v => (f v - f (a v))^2) + av (fun v => (f v - f (b v))^2)) := by
  obtain ⟨c,hc⟩ := centered he f
  have ha : av (fun v => (f v)^2) - (av f)^2 ≤ av (fun v => (f v-c)^2) := by
    cases isEmpty_or_nonempty V with
    | inl he => simp [av]
    | inr h =>
      have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hh : ∑ v, (f v-c)^2 =
          ∑ v, (f v)^2 - 2 * c * ∑ v, f v + Fintype.card V * c^2 := by
        simp_rw [show ∀ x : ℝ, (x-c)^2 = x^2-2*c*x+c^2 from fun x => by ring]
        rw [sum_add_distrib, sum_sub_distrib,← Finset.mul_sum,sum_const, card_univ,nsmul_eq_mul]
      unfold av
      rw [hh,add_div, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hn]
      linarith only [sq_nonneg ((∑ v, f v) / Fintype.card V - c)]
  apply ha.trans
  unfold av
  rw [← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

end SoficEntropy.Permutations
