module

public import AiMath.QuantumAGZSmallBase
public import AiMath.QuantumAGZThreeBitBase
public import AiMath.QuantumAGZNormalizedData
public import AiMath.QuantumAGZNormalizedAlgorithms
public import AiMath.QuantumAGZMixedDiagonal
public import AiMath.QuantumAGZXorRestriction

@[expose] public section

namespace AiMath.Quantum
open Cslib Cslib.BitString PaperLib.QueryComplexity

 theorem agz_fourth_coordinate {n : ℕ} (hn : 4≤n) (i j k : Fin n) :
    ∃l : Fin n,l≠i ∧l≠j ∧l≠k := by
  have hc : ({i,j,k}:Finset (Fin n)).card<(Finset.univ : Finset (Fin n)).card := by
    have hh := (Finset.card_le_three (a:=i) (b:=j) (c:=k))
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨l,hl,hlnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨l,by simpa using hlnot⟩

/-- Constructive AGZ upper classification in the standard binary oracle
model. Every non-needle is computed exactly using at most n−1 queries. The
proof needs no uniqueness assertion for the selected exceptional faces. -/
theorem readout_nonNeedle : ∀n : ℕ,0<n→∀f : Cube n→Bool,¬IsNeedle f→
    ReadoutComputableInMod 2 f (n-1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn f hnot
    cases n with
    | zero => omega
    | succ k =>
      change ReadoutComputableInMod 2 f k
      by_cases hk0 : k=0
      · subst k
        exact readout_one_bit_nonNeedle f hnot
      by_cases hk1 : k=1
      · subst k
        exact readout_two_bit_nonNeedle f hnot
      by_cases hk2 : k=2
      · subst k
        exact readout_three_bit_nonNeedle f hnot
      have hk : 3≤k := by omega
      have hbudget : (k-1)+1=k := by omega
      by_cases hfaces : ∀i,∃b,IsNeedle (agzRestriction f i b)
      · obtain ⟨b,c,⟨D⟩⟩ := agz_normalized_data_of_restriction_needles (by omega) f hfaces
        have hnotg : ¬IsNeedle (agzNormalizeFunction f b c) :=
          fun h=>hnot ((agzNormalize_isNeedle_iff f b c).mp h)
        apply readout_of_normalization f b c
        rcases D.structural_cases with hzero|hone|hmixed
        · exact readout_normalized_all_zero k _ D hzero hnotg
        · exact readout_normalized_all_one k (by omega) _ D hone
        · obtain ⟨i,j,r,hji,hri,hij,hir⟩ := hmixed
          have hrj : r≠j := by
            intro he
            rw [he,hij] at hir
            cases hir
          obtain ⟨l,hli,hlj,hlr⟩ := agz_fourth_coordinate (by omega) i j r
          have hdiag := D.mixed_diagonal_not_isNeedle i j r l hji hri hrj hli hlj hlr hij hir
          obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hji
          have hdiag' : ¬IsNeedle (agzDiagonal (agzNormalizeFunction f b c) i t) := by
            intro hh
            have hs := (agzDiagonal_isNeedle_iff (agzNormalizeFunction f b c) i t).mp hh
            rw [ht] at hs
            exact hdiag hs
          have hrec := ih k (by omega) (by omega) (agzDiagonal (agzNormalizeFunction f b c) i t) hdiag'
          have hcross : ∀x,x i≠x (i.succAbove t)→agzNormalizeFunction f b c x=true := by
            intro x hx
            rw [ht] at hx
            exact D.mixed_cross_constant i j hij x hx
          have hh := readout_of_xor_diagonal (agzNormalizeFunction f b c) i t true hcross hrec
          rwa [hbudget] at hh
      · push_neg at hfaces
        obtain ⟨i,hi⟩ := hfaces
        have hb (b : Bool) := ih k (by omega) (by omega) (agzRestriction f i b) (hi b)
        have hh := readout_of_restrictions f i hb
        rwa [hbudget] at hh

#print axioms readout_nonNeedle
end AiMath.Quantum
