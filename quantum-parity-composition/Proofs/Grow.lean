module
public import Proofs.Walsh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Doubling a code, with an excluded region for its translates. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


def hits (D C : Finset (Finset A)) (s : Finset A) := #{u ∈ D | u ∆ s ∈ C}
def misses (D C : Finset (Finset A)) : Finset (Finset A) :=
  {s : Finset A | ∀ u ∈ D, u ∆ s ∉ C}
def grow (D : Finset (Finset A)) (s : Finset A) := D ∪ D.map (shift s).toEmbedding

abbrev N (A : Type) [Fintype A] := 2^Fintype.card A

theorem hits_total (D C : Finset (Finset A)) :
    ∑ s, hits D C s = #D * #C := by
  simp only [hits,card_filter]
  rw [sum_comm]
  have e (u : Finset A) : ∑ s, (if u ∆ s ∈ C then 1 else 0 : ℕ) = #C := by
    refine ((shift u).sum_comp (fun j => (if j ∈ C then 1 else 0 : ℕ))).trans ?_
    simp
  simp [e]

theorem low_hits (D C : Finset (Finset A)) : ∃ s, hits D C s * N A ≤ #D * #C := by
  obtain ⟨s,_,h⟩ := exists_min_image univ (hits D C) univ_nonempty
  have g := sum_le_sum (s:=univ) h
  rw [hits_total,sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,mul_comm] at g
  exact ⟨s,g⟩

theorem many_shifts (D H : Finset (Finset A)) : N A ≤ #(misses D H) + #D * #H := by
  have e (s : Finset A) : (1:ℕ) ≤ (if s ∈ misses D H then 1 else 0) + hits D H s := by
    by_cases h : s ∈ misses D H
    · simp [h]
    have hu : ∃ u ∈ D, u ∆ s ∈ H := by simpa [misses] using h
    obtain ⟨u,i,g⟩ := hu
    have := card_pos.mpr (show {u ∈ D | u ∆ s ∈ H}.Nonempty from ⟨u,mem_filter.mpr ⟨i,g⟩⟩)
    rw [ite_eq_right h,zero_add]; exact this
  have g := sum_le_sum (s:=univ) (fun s _ => e s)
  rw [sum_add_distrib,hits_total] at g
  simpa [N,Fintype.card_finset] using g

omit [Fintype A] in
theorem mem_grow {s u : Finset A} : u ∈ grow D s ↔ u ∈ D ∨ s ∆ u ∈ D := by
  simp only [grow,mem_union,mem_map,Equiv.toEmbedding_apply]
  refine or_congr_right  ⟨?_,fun h => ⟨_,h,cancel _ _⟩⟩
  rintro ⟨v,hv,rfl⟩
  rwa [show shift s v = s ∆ v from rfl,cancel]

omit [Fintype A] in
theorem grow_lin (h : lin D) (s : Finset A) : lin (grow D s) := by
  refine ⟨mem_grow.mpr (Or.inl h.1),fun u hu v hv => mem_grow.mpr ?_⟩
  have e : s ∆ (u ∆ v) = u ∆ (s ∆ v) := by ac_rfl
  rcases mem_grow.mp hu with a|a <;>rcases mem_grow.mp hv with b|b
  · exact Or.inl (h.2 _ a _ b)
  · exact Or.inr (e.symm ▸ h.2 _ a _ b)
  · rw [← symmDiff_assoc];exact Or.inr (h.2 _ a _ b)
  left
  have g := h.2 _ a _ b
  rwa [show s ∆ u ∆ (s ∆ v) = s ∆ (s ∆ (u ∆ v)) from by ac_rfl,cancel] at g

theorem grow_size (D C : Finset (Finset A)) (s : Finset A) :
    #(misses (grow D s) C) = hits (misses D C) (misses D C) s := by
  unfold hits
  congr 1
  ext x
  simp only [misses,mem_filter,mem_univ,true_and,mem_grow]
  constructor
  · intro h
    refine ⟨fun u hu => h _ (.inl hu),fun u hu => ?_⟩
    have e : (s ∆ u) ∆ x = u ∆ (x ∆ s) := by ac_rfl
    rw [← e]
    exact h _ (.inr (by rwa [cancel]))
  rintro ⟨g,h⟩ u (hu | hu)
  · exact g u hu
  have e := h _ hu
  rwa [show s ∆ u ∆ (x ∆ s) = s ∆ (s ∆ (u ∆ x)) by ac_rfl,cancel] at e

theorem step (h : (misses D H).Nonempty) (C : Finset (Finset A)) :
    ∃ s ∈ misses D H, #(misses (grow D s) C) * #(misses D H) ≤ #(misses D C)^2 := by
  let T := misses D C
  obtain ⟨s,hs,k⟩ := exists_min_image _ (hits T T) h
  refine ⟨s,hs,?_⟩
  rw [grow_size,mul_comm,← smul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum k) ?_
  have e := sum_le_sum_of_subset_of_nonneg (f:=hits T T) (subset_univ (misses D H))
    (fun _ _ _ => Nat.zero_le _)
  rw [hits_total] at e
  exact e.trans_eq (sq _).symm

end Code
end ParityComposition
