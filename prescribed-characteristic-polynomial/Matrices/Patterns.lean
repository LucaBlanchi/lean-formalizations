module

public import Mathlib.Tactic.FinCases
public import Matrices.SplitCount
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section


namespace Matrices
open Polynomial

/-- A factorization pattern is counted once per matrix, regardless of how
many assignments of factors to equal-sized blocks are possible. -/
def HasPattern {r : ℕ} (k : Fin r → ℕ) (p : ℚ[X]) (irr : Bool) : Prop :=
  ∃ f : Fin r → ℚ[X], (∀ i, (f i).Monic ∧ (f i).natDegree = k i ∧
    (irr = true → Irreducible (f i))) ∧
    Pairwise (fun i j => IsCoprime (f i) (f j)) ∧ p = ∏ i, f i

noncomputable def patternCount (n : ℕ) {r : ℕ} (k : Fin r → ℕ)
    (b : Body) (T : ℝ) (irr : Bool) : ℕ :=
  (family b T (fun A : Mat n => HasPattern k A.charpoly irr)).card

theorem hasPattern_two {k l : ℕ} {p : ℚ[X]} :
    HasPattern ![k,l] p false ↔ HasSplit k l p := by
  constructor
  · rintro ⟨f,h,c,e⟩
    exact ⟨f 0,f 1,(h 0).1,(h 1).1,c (by decide : (0 : Fin 2) ≠ 1),
      (h 0).2.1,(h 1).2.1,e.trans (Fin.prod_univ_two f)⟩
  · rintro ⟨u,v,hu,hv,hc,ku,kv,e⟩
    refine ⟨![u,v],?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨hu,ku,by simp⟩
      · exact ⟨hv,kv,by simp⟩
    · intro i j h
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · exact hc
      · exact hc.symm
      · exact (h rfl).elim
    · rw [Fin.prod_univ_two]
      exact e

theorem patternCount_two (n k l : ℕ) (b : Body) (T : ℝ) :
    patternCount n ![k,l] b T false = splitDegreeCount n k l b T := by
  unfold patternCount splitDegreeCount
  simp only [hasPattern_two]

theorem irreducible_pattern_le (n : ℕ) {r : ℕ} (k : Fin r → ℕ) (b : Body) (T : ℝ) :
    patternCount n k b T true ≤ patternCount n k b T false := by
  apply Finset.card_le_card
  intro A h
  obtain ⟨ha,f,hf,hc,e⟩ := mem_family.mp h
  exact mem_family.mpr ⟨ha,f,fun i => ⟨(hf i).1,(hf i).2.1,by simp⟩,hc,e⟩

end Matrices
