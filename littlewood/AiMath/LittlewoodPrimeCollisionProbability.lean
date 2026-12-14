module

public import AiMath.LittlewoodEqualResidueBlocks
public import AiMath.LittlewoodDisjointFiniteEvents

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- Collision mass for ell independent binomial counts with m trials each.
The sign-sum formulation in (4.3) is the same mass, with a different lattice
coordinate. This definition does not assert its asymptotic formula. -/
noncomputable def primeCollisionMass (ell m : ℕ) : ℝ :=
  ∑ t : Fin (m+1),((m.choose t.val:ℝ)/(2:ℝ)^m)^ell

theorem trueBitCount_le_length {m : ℕ} (w : Fin m → Bool) : trueBitCount w≤m := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem uniformProbability_binomial_collision (ell m : ℕ) (hell : 0<ell)
    (r₀ : Fin ell) :
    uniformProbability (fun v : Fin ell → Fin m → Bool => ∀ r,trueBitCount (v r)=trueBitCount (v r₀))=
      primeCollisionMass ell m := by
  let E := fun (t : Fin (m+1)) (v : Fin ell → Fin m → Bool) => ∀ r,trueBitCount (v r)=t.val
  have hevent : (fun v : Fin ell → Fin m → Bool => ∀ r,trueBitCount (v r)=trueBitCount (v r₀))=
      (fun v => ∃ t : Fin (m+1),E t v) := by
    funext v
    apply propext
    constructor
    · intro h
      exact ⟨⟨trueBitCount (v r₀),by have := trueBitCount_le_length (v r₀); omega⟩,h⟩
    · rintro ⟨t,ht⟩ r
      exact (ht r).trans (ht r₀).symm
  rw [hevent,uniformProbability_exists_unique_eq_sum E (by
    intro v t u ht hu
    apply Fin.ext
    exact (ht r₀).symm.trans (hu r₀))]
  unfold primeCollisionMass
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = ∏ r : Fin ell,uniformProbability (fun w : Fin m → Bool => trueBitCount w=t.val) := by
      exact (uniformProbability_fintype_congr _ _ (E t)).trans
        (uniformProbability_pi (fun (_r : Fin ell) (w : Fin m → Bool) => trueBitCount w=t.val))
    _ = _ := by
      simp only [uniformProbability_trueBitCount,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Exact full-sign probability when the coefficient count is ell*m. The
block equivalence proves both the equal block sizes and independence. -/
theorem fullSignProbability_prime_collision {ell : ℕ} (hp : ell.Prime) (m : ℕ) :
    uniformProbability (fun w : Fin (ell*m) → Bool => cyclotomic ell ℤ ∣ fullSignPolynomial w)=
      primeCollisionMass ell m := by
  simp_rw [cyclotomic_prime_dvd_blocks_iff hp]
  rw [uniformProbability_equiv (residueBlockWordEquiv ell m hp.pos)
    (fun v : Fin ell → Fin m → Bool => ∀ r,trueBitCount (v r)=
      trueBitCount (v ⟨ell-1,by have := hp.pos; omega⟩))]
  exact uniformProbability_binomial_collision ell m hp.pos _

/-- The probability in the manuscript's actual monic law. The assumption
m≥1 prevents replacing an empty all-sign polynomial by the monic constant. -/
theorem signProbability_prime_collision {ell : ℕ} (hp : ell.Prime) {m : ℕ} (hm : 1≤m) :
    signProbability (ell*m-1) (fun p => cyclotomic ell ℤ ∣ p)=primeCollisionMass ell m := by
  rw [← uniformProbability_fullSign_divisor]
  have he : ell*m-1+1=ell*m := by have := Nat.mul_pos hp.pos (show 0<m by omega); omega
  rw [he]
  exact fullSignProbability_prime_collision hp m

#print axioms signProbability_prime_collision
end AiMath.Littlewood
