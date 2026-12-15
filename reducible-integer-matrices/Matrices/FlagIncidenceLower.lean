module

public import Matrices.FlagEntryLower
public import Matrices.FlagPrimaryMultiplicity
public import Matrices.FrobeniusDensity
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section


namespace Matrices
open Matrix Module MeasureTheory Metric Finset
noncomputable section
variable {n r p : ℕ}

theorem cyclic_labels_exist (m : Fin r → ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (B : FlagDiagonal m (ZMod p)), HasCyclicLabels m B := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (2 * (∑ i, m i)^2)
  let _ : Fact p.Prime := ⟨hpr⟩
  let σ := fun i => finRotate (m i)
  have he := frobenius_density (k := m) σ hp
  have hh : 0 < Nat.card {A : FlagDiagonal m (ZMod p) // FrobeniusTuple σ A} :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hpr.pos _) he)
  obtain ⟨B,hB⟩ := (Nat.card_pos_iff.mp hh).1.some
  exact ⟨p, inferInstance,B,hB⟩

theorem flag_incidence_sum {m : Fin (r+1) → ℕ} (hm : ∀ i, 0 < m i)
    (hn : ∑ i, m i = n) (b : Body) (T : ℝ)
    (s : Finset (Fin r → RatSpace n)) (hs : ∀ F ∈ s, flagSteps m ⊥ F)
    (t : (Fin r → RatSpace n) → Finset (Mat n))
    (ht : ∀ F ∈ s, ∀ A ∈ t F, InRegion b T A ∧ HasPattern m A.charpoly true ∧
      ∀ i, (F i).map A.toLin' ≤ F i) :
    (∑ F ∈ s, (t F).card) ≤ patternCount n m b T true * (r+1).factorial := by
  classical
  let S := family b T (fun A : Mat n => HasPattern m A.charpoly true)
  have hsub (F) (hF : F ∈ s) : t F ⊆ S := by
    intro A hA
    obtain ⟨hr,hp,_⟩ := ht F hF A hA
    exact mem_family.mpr ⟨hr,hp⟩
  have hf (F) (hF : F ∈ s) : (t F).card = ∑ A ∈ S, if A ∈ t F then 1 else 0 := by
    rw [← sum_filter,show S.filter (· ∈ t F) = t F from by
      ext A
      exact mem_filter.trans (and_iff_right_of_imp (fun h => hsub F hF h))]
    simp
  rw [sum_congr rfl hf, sum_comm]
  change _ ≤ S.card * _
  rw [← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro A hA
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  refine invariant_flag_multiplicity hm hn A (mem_family.mp hA).2 _ ?_
  intro F hF
  obtain ⟨hF,hA⟩ := mem_filter.mp hF
  exact ⟨hs F hF,(ht F hF A hA).2.2⟩

end
end Matrices
