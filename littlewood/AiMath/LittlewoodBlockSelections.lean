module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- Use positions 1,...,e-1 of the low block, leaving position e to the
high block. This avoids counting the one overlapping position twice. -/
noncomputable def lowBlockSelection (e : ℕ) (p : ℕ → Prop) [DecidablePred p] : Finset (Fin e) :=
  Finset.univ.filter (fun i => i.val+1<e ∧ p (i.val+1))

noncomputable def highBlockSelection (d e : ℕ) (p : ℕ → Prop) [DecidablePred p] : Finset (Fin d) :=
  Finset.univ.filter (fun i => p (d+e-(i.val+1)))

theorem lowBlockSelection_card (e : ℕ) (p : ℕ → Prop) [DecidablePred p] (h0 : ¬ p 0) :
    (lowBlockSelection e p).card=((Finset.range e).filter p).card := by
  apply Finset.card_bij (fun i _ => i.val+1)
  · intro i hi
    obtain ⟨_,hi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1,hi.2⟩
  · intro i _ j _ h
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hje,hpj⟩ := Finset.mem_filter.mp hj
    have hjlt := Finset.mem_range.mp hje
    have hjpos : 0<j := by
      by_contra hn
      have heq : j=0 := by omega
      exact h0 (heq ▸ hpj)
    refine ⟨⟨j-1,by omega⟩,?_,by change j-1+1=j; omega⟩
    have heq : j-1+1=j := by omega
    simp only [lowBlockSelection,Finset.mem_filter,Finset.mem_univ,true_and,heq]
    exact ⟨hjlt,hpj⟩

theorem highBlockSelection_card (d e : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (highBlockSelection d e p).card=((Finset.range d).filter (fun k => p (e+k))).card := by
  apply Finset.card_bij (fun i _ => d-1-i.val)
  · intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    have heq : e+(d-1-i.val)=d+e-(i.val+1) := by have := i.isLt; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := i.isLt; omega),by simpa only [heq] using hp⟩
  · intro i _ j _ h
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  · intro k hk
    obtain ⟨hkd,hpk⟩ := Finset.mem_filter.mp hk
    have hklt := Finset.mem_range.mp hkd
    refine ⟨⟨d-1-k,by omega⟩,?_,by change d-1-(d-1-k)=k; omega⟩
    have heq : d+e-(d-1-k+1)=e+k := by omega
    simpa only [highBlockSelection,Finset.mem_filter,Finset.mem_univ,true_and,heq] using hpk

/-- Count a window by these two disjoint blocks, provided neither endpoint
is selected. The statement applies to both parity-zero and residue-two tests. -/
theorem window_count_by_blocks (d e : ℕ) (p : ℕ → Prop) [DecidablePred p] (h0 : ¬p 0) (hN : ¬p (d+e)) :
    ((Finset.range (d+e+1)).filter p).card =
      (lowBlockSelection e p).card+(highBlockSelection d e p).card := by
  rw [lowBlockSelection_card e p h0,highBlockSelection_card]
  calc
    _ = ∑ j ∈ Finset.range (d+e+1), if p j then (1:ℕ) else 0 := by
      simpa only [Nat.cast_id] using (Finset.sum_boole (R:=ℕ) p (Finset.range (d+e+1))).symm
    _ = ∑ j ∈ Finset.range (d+e), if p j then (1:ℕ) else 0 := by
      rw [Finset.sum_range_succ]
      simp only [ite_eq_right hN,add_zero]
    _ = (∑ j ∈ Finset.range e, if p j then (1:ℕ) else 0) +
        ∑ k ∈ Finset.range d, if p (e+k) then (1:ℕ) else 0 := by
      rw [show d+e=e+d by omega,Finset.sum_range_add]
    _ = _ := by simp

/-- Counting on Fin(N+1) and on the corresponding natural-number window
are exactly equivalent, as needed for the integer norm budget. -/
theorem fin_window_filter_card (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin (N+1) => p i.val)).card =
      ((Finset.range (N+1)).filter p).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,(Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    obtain ⟨hj,hp⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,by simpa using hp,rfl⟩

#print axioms window_count_by_blocks
end AiMath.Littlewood
