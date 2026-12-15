module

public import Matrices.Patterns
public import Matrices.EigenSubset

@[expose] public section


namespace Matrices
open Polynomial

theorem irreducible_pair_without_root {p : ℚ[X]} {k l : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (h : HasPattern ![k,l] p true) :
    ¬ Irreducible p ∧ ¬ ∃ z : ℤ, p.IsRoot (z : ℚ) := by
  obtain ⟨f,hf,_,he⟩ := h
  have h0 := (hf 0).2.2 rfl
  have h1 := (hf 1).2.2 rfl
  have e0 : (f 0).natDegree = k := (hf 0).2.1
  have e1 : (f 1).natDegree = l := (hf 1).2.1
  rw [he,Fin.prod_univ_two]
  constructor
  · intro hi
    exact (hi.isUnit_or_isUnit rfl).elim h0.not_isUnit h1.not_isUnit
  · rintro ⟨z,hz⟩
    rw [Polynomial.IsRoot.def,eval_mul] at hz
    exact (mul_eq_zero.mp hz).elim
      (h0.not_isRoot_of_natDegree_ne_one (by omega) (x := (z : ℚ)))
      (h1.not_isRoot_of_natDegree_ne_one (by omega) (x := (z : ℚ)))

theorem quadratic_lower {n : ℕ} (hn : 4 ≤ n) (b : Body) (T : ℝ) :
    patternCount n ![2,n-2] b T true ≤ reducibleCount n b T - eigenvalueCount n b T := by
  rw [← card_reducible_without_integer_root (by omega : 2 ≤ n)]
  apply Finset.card_le_card
  intro A h
  obtain ⟨ha,hp⟩ := mem_family.mp h
  exact mem_family.mpr ⟨ha,irreducible_pair_without_root le_rfl (by omega : 2 ≤ n-2) hp⟩
end Matrices
