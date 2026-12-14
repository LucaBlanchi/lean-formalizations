module

public import AiMath.LittlewoodBinomialTailMass
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped BigOperators Classical

def signSumValue (m : ℕ) (k : Fin (m+1)) : ℤ := (m:ℤ)-2*(k.val:ℤ)

noncomputable def signSumAtom (m : ℕ) (t : ℤ) : ℝ :=
  uniformProbability (fun w : Fin m → Bool => wordRealSignSum w=(t:ℝ))

theorem signSumValue_injective (m : ℕ) : Function.Injective (signSumValue m) := by
  intro k j h
  apply Fin.ext
  dsimp [signSumValue] at h
  omega

theorem signSumAtom_value (m : ℕ) (k : Fin (m+1)) :
    signSumAtom m (signSumValue m k)=(m.choose k.val:ℝ)/(2:ℝ)^m := by
  have he : (fun w : Fin m → Bool => wordRealSignSum w=(signSumValue m k:ℝ))=
      (fun w => trueBitCount w=k.val) := by
    funext w
    apply propext
    rw [wordRealSignSum_eq_true_count]
    simp only [signSumValue,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    constructor
    · intro h
      have hh : (trueBitCount w:ℝ)=(k.val:ℝ) := by linarith
      exact_mod_cast hh
    · intro h
      rw [h]
  rw [signSumAtom,he,uniformProbability_trueBitCount]

theorem signSumAtom_zero_off_range (m : ℕ) (t : ℤ) (ht : t∉Set.range (signSumValue m)) :
    signSumAtom m t=0 := by
  have he : (fun w : Fin m → Bool => wordRealSignSum w=(t:ℝ))=(fun _ => False) := by
    funext w
    apply propext
    constructor
    · intro h
      apply ht
      let k : Fin (m+1) := ⟨trueBitCount w,by have := trueBitCount_le_length w; omega⟩
      refine ⟨k,?_⟩
      rw [wordRealSignSum_eq_true_count] at h
      dsimp [signSumValue,k]
      exact_mod_cast h
    · exact False.elim
  rw [signSumAtom,he,uniformProbability_false]

/-- Reindex the entire integer-valued distribution, including its zero
masses outside the possible parity-constrained sign sums. -/
theorem integer_binomial_tail_eq {ell : ℕ} (hell : 0<ell) (m : ℕ) (T : ℝ) :
    (∑' t : ℤ,if T≤|(t:ℝ)| then (signSumAtom m t)^ell else 0)=binomialSignTailMass ell m T := by
  let f : ℤ → ℝ := fun t => if T≤|(t:ℝ)| then (signSumAtom m t)^ell else 0
  have hs : Function.support f ⊆ Set.range (signSumValue m) := by
    intro t ht
    by_contra hn
    have hz := signSumAtom_zero_off_range m t hn
    exact ht (by simp [f,hz,Nat.ne_of_gt hell])
  have he := (signSumValue_injective m).tsum_eq hs
  change (∑' t : ℤ,f t)=_
  rw [← he,tsum_fintype]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [f]
  rw [signSumAtom_value]
  simp only [signSumValue,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]

/-- The literal integer-indexed discarded sum in the proof after (4.3). -/
theorem integer_binomial_collision_cutoff_tail {ell m : ℕ} (hell : 0<ell) (hm : 0<m) :
    (∑' t : ℤ,if (m:ℝ)^(9/16:ℝ)≤|(t:ℝ)| then (signSumAtom m t)^ell else 0)≤
      2*Real.exp (-((m:ℝ)^(1/8:ℝ))/2) := by
  rw [integer_binomial_tail_eq hell]
  exact binomial_collision_cutoff_tail hell hm

#print axioms integer_binomial_collision_cutoff_tail
end AiMath.Littlewood
