module

public import Matrices.RemainderUpper

@[expose] public section


namespace Matrices
open Polynomial Finset Filter Real Asymptotics
noncomputable section

/-- The counting function in Lemma 4, with fixed degree and multiplicity. -/
def irreduciblePowerCount (n k m : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ∃ f : ℚ[X], f.Monic ∧ Irreducible f ∧
    f.natDegree=k ∧ A.charpoly=f^m)).card

theorem irreduciblePowerCount_le {n k m : ℕ} (hk : 2 ≤ k) (b : Body) (T : ℝ) :
    irreduciblePowerCount (n+1) k m b T ≤ defectCount n m b T + cyclicCount n m b T := by
  classical
  let S := family b T (fun A : Mat (n+1) => PrimaryDefect m A)
  let U := family b T (fun A : Mat (n+1) => CyclicPower m A)
  refine (card_le_card (show family b T (fun A : Mat (n+1) =>
    ∃ f : ℚ[X], f.Monic ∧ Irreducible f ∧ f.natDegree=k ∧ A.charpoly=f^m) ⊆ S∪U from ?_)).trans
      (card_union_le S U)
  intro A hA
  obtain ⟨ha,f,hf,hi,hd,hc⟩ := mem_family.mp hA
  have hdeg : 2 ≤ f.natDegree := hd.symm ▸ hk
  rcases primary_cases hf hi hc with he|⟨s,hs,he⟩
  · exact mem_union.mpr (Or.inr (mem_family.mpr ⟨ha,f,hf,hi,hdeg,hc,he⟩))
  · exact mem_union.mpr (Or.inl (mem_family.mpr ⟨ha,f,s,hf,hi,hdeg,hc,hs,he⟩))

/-- Lemma 4, including the exact exponent printed in the manuscript. -/
theorem irreduciblePowerCount_isBigO {n k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hn : n=k*m) (b : Body) :
    (fun T => (irreduciblePowerCount n k m b T : ℝ)) =O[atTop]
      (fun T : ℝ => T^(n^2-2*n+3)*log T) := by
  have hn4 : 4 ≤ n := by nlinarith
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨A,hA,hdef⟩ := defectCount_upper n b
  obtain ⟨B,hB,hcyc⟩ := cyclic_count_upper n (m-2) b
  have he : m-2+2=m := Nat.sub_add_cancel hm
  have hex : (n+1)^2-2*(n+1)+3=(n+1)^2+3-2*(n+1) := by
    have hh : 2*(n+1) ≤ (n+1)^2 := by nlinarith
    omega
  refine Asymptotics.isBigO_iff.mpr ⟨A+B,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have hc := (Nat.cast_le (α := ℝ)).mpr (irreduciblePowerCount_le (n := n) (m := m) hk b T)
  rw [Nat.cast_add] at hc
  have hcy := hcyc ht
  rw [he] at hcy
  have hb := hc.trans (add_le_add (hdef ht m) hcy)
  rw [← add_mul,← add_mul,← hex] at hb
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith : 0 ≤ T) _) (log_nonneg (by linarith)))]
  simpa only [mul_assoc] using hb

end
end Matrices
