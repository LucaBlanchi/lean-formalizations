module
public import Proofs.Permutations.Union

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}

open Equiv

def failures (V : Type) [Fintype V] : Finset (Perm V × Perm V) :=
  univ.filter (fun p => ¬ expands (fun _ => ()) p.1 p.2 256)

theorem cover : failures V ⊆ (Finset.Icc 1 (Fintype.card V / 2)).biUnion (failAt V) := by
  rintro ⟨a,b⟩ h
  have he : ¬ expands (fun _ => ()) a b 256 := (mem_filter.mp h).2
  have hs : ¬ ∀ E : Finset V, 2 * E.card ≤ Fintype.card V →
      E.card ≤ 256 * (exits a b E).card := by
    intro hh
    refine he ⟨fun _ => ⟨rfl,rfl⟩,fun _ E _ ht => hh E ?_⟩
    exact ht.trans (card_le_univ _)
  push Not at hs
  obtain ⟨E,hc,hb⟩ := hs
  refine mem_biUnion.mpr ⟨E.card,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  exact mem_biUnion.mpr ⟨E,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_filter.mpr ⟨mem_univ _,hb⟩⟩

theorem series (J : Finset ℕ) : ∑ j ∈ J, (8/9:ℝ)^j ≤ 9 := by
  let n := J.sup id + 1
  have hs : J ⊆ Finset.range n := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) ?_
  have h : ∀ k : ℕ, ∑ j ∈ Finset.range k, (8/9:ℝ)^j = 9 - 9 * (8/9:ℝ)^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ];ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem tail {m : ℕ} (hm : m^4 ≤ Fintype.card V) :
    m * (failures V).card ≤ 9 * Fintype.card (Perm V)^2 := by
  let T := Finset.Icc 1 (Fintype.card V / 2)
  have he : ((failures V).card : ℝ) ≤ ∑ j ∈ T, ((failAt V j).card : ℝ) := by
    exact_mod_cast ((card_le_card cover).trans card_biUnion_le :
      (failures V).card ≤ ∑ j ∈ T, (failAt V j).card)
  have hh : (m:ℝ) * (failures V).card ≤ 9 * (Fintype.card (Perm V) : ℝ)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (series T)
      (sq_nonneg (Fintype.card (Perm V) : ℝ)))
    rw [Finset.mul_sum,Finset.sum_mul]
    exact sum_le_sum fun j hj => at_size (mem_Icc.mp hj).1
      (by have := (mem_Icc.mp hj).2; omega) hm
  exact_mod_cast hh

end SoficEntropy.Permutations
