module

public import Matrices.CoprimeFlagHeight
public import Matrices.PatternFlag
public import Matrices.NoLinear

@[expose] public section


namespace Matrices
open Polynomial Module

variable {n r : ℕ} {T : ℝ} {f : Fin r → ℚ[X]}

/-- The same height constant works for every cut of a coprime factorization,
including the empty and complete prefixes. -/
theorem flag_prefix_height {A : Matrix (Fin n) (Fin n) ℤ}
    (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T) (hm : ∀ j, (f j).Monic)
    (hc : Pairwise fun j k => IsCoprime (f j) (f k))
    (he : (A.map (Int.castRingHom ℚ)).charpoly = ∏ j, f j) (i : ℕ) :
    let W := flagKernel (A.map (Int.castRingHom ℚ)).toLin' f i
    let s := ∑ j : Fin r with j.val < i, (f j).natDegree
    finrank ℚ W = s ∧ rationalHeight W ≤ flagHeightConstant n * T ^ (s * (n - s)) := by
  have hp := (prefix_mul_suffix f i).trans he.symm
  obtain ⟨_,hr,hh⟩ := coprime_flag_height hT hA (suffixProduct_monic hm i)
    (prefix_coprime_suffix hc i) hp
  have hd := congrArg natDegree hp
  rw [natDegree_mul (prefixProduct_monic hm i).ne_zero (suffixProduct_monic hm i).ne_zero,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hd
  have hs : (suffixProduct f i).natDegree = n - (prefixProduct f i).natDegree := by omega
  rw [hs, prefixProduct_natDegree hm] at hh
  rw [prefixProduct_natDegree hm] at hr
  exact ⟨hr,hh⟩

/-- A pattern in either counting region supplies a single invariant flag
satisfying all rank and height bounds simultaneously. -/
theorem HasPattern.flag_height {A : Mat n} {b : Body} {k : Fin r → ℕ} {irr : Bool}
    (h : HasPattern k A.charpoly irr) (hT : 0 ≤ T) (hA : InRegion b T A) :
    ∃ W : ℕ → Submodule ℚ (Fin n → ℚ), Monotone W ∧ W 0 = ⊥ ∧ W r = ⊤ ∧
      (∀ i, ∀ x ∈ W i, A.toLin' x ∈ W i) ∧
      ∀ i, let s := ∑ j : Fin r with j.val < i, k j
        finrank ℚ (W i) = s ∧ rationalHeight (W i) ≤ flagHeightConstant n * T ^ (s * (n - s)) := by
  obtain ⟨f,hf,hc,he⟩ := h
  have ha : aeval A.toLin' (∏ j, f j) = 0 := by
    rw [← he, ← Matrix.charpoly_toLin', LinearMap.aeval_self_charpoly]
  refine ⟨flagKernel A.toLin' f, flagKernel_mono _ _, flagKernel_zero _ _,
    flagKernel_last ha, fun i _ hx => flagKernel_invariant _ _ i hx, ?_⟩
  obtain ⟨B,hB⟩ := hA.integer_lift
  change B.map (Int.castRingHom ℚ) = A at hB
  have hb : ∀ i j, |(B i j : ℝ)| ≤ T := by
    intro i j
    obtain ⟨z,hz,ht⟩ := hA.1 i j
    have hij : (B i j : ℚ) = z := (congrArg (fun M => M i j) hB).trans hz
    rwa [Int.cast_injective (α := ℚ) hij]
  intro i
  have hcut := flag_prefix_height hT hb (fun j => (hf j).1) hc (hB.symm ▸ he) i
  rw [hB] at hcut
  simpa only [show ∀ j, (f j).natDegree = k j from fun j => (hf j).2.1] using hcut

end Matrices
