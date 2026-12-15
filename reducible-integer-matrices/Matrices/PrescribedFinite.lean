module

public import Matrices.PrescribedRoot

@[expose] public section

namespace Matrices.LocalOrder.PowerOrder

variable {a k p : ℕ} {O : Type} [CommRing O] [IsAddTorsionFree O]
  [Module.Free ℤ O] [Module.Finite ℤ O]

theorem padicCount_good (P : PowerOrder O k) (a : ℕ) (hp : p.Prime)
    (hg : ¬ p ∣ P.R.toAddSubgroup.index) : P.padicCount a p = 1 := by
  apply le_antisymm ((P.padicCount_le a hp).trans_eq (P.localCount_good a hp hg))
  let : Fact p.Prime := ⟨hp⟩
  have hf := ((P.completion p).count_le P a).1
  rw [padicCount,dite_eq_left hp]
  exact (Set.ncard_pos hf).mpr ⟨⊤,fun _ _ => Submodule.mem_top,by simp⟩

end Matrices.LocalOrder.PowerOrder

namespace Matrices.Prescribed
open NumberField LocalOrder Polynomial Finset

/-- Finite-place lattice cost expressed using the index in Theorem 1. -/
theorem finite_lattice_product {p : ℚ[X]} [Fact (Irreducible p)] {k n a : ℕ}
    (hm : p.Monic) (hk : p.natDegree = k+1)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p)
    (hn : a*p.natDegree ≤ n) :
    ∃ P : PowerOrder (𝓞 (AdjoinRoot p)) k,
      algebraMap _ (AdjoinRoot p) P.θ = AdjoinRoot.root p ∧
      P.R.toAddSubgroup.index = orderIndex p ∧
      (∀ l : ℕ,l.Prime → ¬ l ∣ orderIndex p → P.padicCount a l = 1) ∧
      (∏ l ∈ (orderIndex p).primeFactors,P.padicCount a l) ≤
        (orderIndex p)^(a^2) * (orderIndex p).divisors.card^localExponent n := by
  obtain ⟨P,hP,h⟩ := rootOrder hm hk hi
  refine ⟨P,hP,h,?_,?_⟩
  · rw [← h]
    exact fun _ hp hg => P.padicCount_good a hp hg
  · rw [← h]
    rw [hk] at hn
    exact P.padic_product hn

end Matrices.Prescribed
