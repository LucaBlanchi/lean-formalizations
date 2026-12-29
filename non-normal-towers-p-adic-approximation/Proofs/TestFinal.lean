module

public import Proofs.TestLimit
public import Proofs.TestStage

/-! Section 3: arbitrary open sequences, with no nesting assumption,
for rational and finite-field Betti numbers and prime-to-p torsion. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {E A B R K : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [CommRing R] [Field K] [AddCommGroup A] [AddCommGroup B]
  {p : ℕ} [hp : Fact p.Prime] {N : ℕ → Subgroup E}

lemma VirtualBasis.unit (v : VirtualBasis p N) (i : ℕ) [(N i).Normal] {H : Subgroup E}
    (sub : H ≤ N 0) (unit : IsUnit (p:R)) :
    IsUnit (Nat.card (H.map (QuotientGroup.mk' (N i))) : R) := by
  obtain ⟨t,ht⟩ := v.image i sub
  rw [ht,Nat.cast_pow]
  exact unit.pow _

theorem finite_test_proof [Finite K] [Module K A] [Module K B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E K A B)
    (fin : ∀ i, FiniteDimensional K (C.downstairs (N i)))
    (co : (Nat.card K).Coprime p) (unit : IsUnit (p:K)) :
    TestLimit p (fun H => finrank K (C.downstairs H)) := by
  refine from_transitive v fg _ ?_
  intro m
  obtain ⟨d,hd⟩ := ord_eventually Finite.one_lt_card co m
  refine ⟨d+1,?_⟩
  intro H sub test i le
  have := v.normal i
  have := (v.tower.2.1 i).index
  have : FiniteDimensional K (C.level (N i)).upstairs := fin i
  change finrank K (C.downstairs H) ≡ finrank K (C.downstairs (N i)) [MOD p^m]
  rw [(C.levelEquiv (N i) le).finrank_eq,
    ((C.level (N i)).transfer _ (v.unit i sub unit)).finrank_eq]
  exact (finite_test test (v.tower.2.1 i) (QuotientGroup.ker_mk' (N i)).ge
    (C.level (N i)).action (co.pow_right _)).of_dvd hd

theorem rat_test_proof [Module ℚ A] [Module ℚ B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E ℚ A B)
    (fin : ∀ i, FiniteDimensional ℚ (C.downstairs (N i))) :
    TestLimit p (fun H => finrank ℚ (C.downstairs H)) := by
  have co : (p+1).Coprime p := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have unit : IsUnit (p:ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine from_transitive v fg _ ?_
  intro m
  obtain ⟨d,hd⟩ := ord_eventually (Nat.succ_lt_succ hp.out.pos) co m
  refine ⟨d+1,?_⟩
  intro H sub test i le
  have := v.normal i
  have := (v.tower.2.1 i).index
  have : FiniteDimensional ℚ (C.level (N i)).upstairs := fin i
  change finrank ℚ (C.downstairs H) ≡ finrank ℚ (C.downstairs (N i)) [MOD p^m]
  rw [(C.levelEquiv (N i) le).finrank_eq,
    ((C.level (N i)).transfer _ (v.unit i sub unit)).finrank_eq]
  refine (rational_test test (v.tower.2.1 i) (QuotientGroup.ker_mk' (N i)).ge
    (C.level (N i)).action (Nat.succ_ne_zero p) (co.pow_right _) ?_).of_dvd hd
  obtain ⟨t,ht⟩ := v.image i sub
  rw [ht]
  exact co.symm.pow_left _

theorem tor_test_proof [Module R A] [Module R B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E R A B)
    (fin : ∀ i, Finite (Away p (C.downstairs (N i)))) (unit : IsUnit (p:R)) :
    TestLimit p (fun H => Nat.card (Away p (C.downstairs H))) := by
  refine from_transitive v fg _ ?_
  intro m
  refine ⟨m,?_⟩
  intro H sub test i le
  have := v.normal i
  have := (v.tower.2.1 i).index
  have : Finite (Away p (C.level (N i)).upstairs) := fin i
  change Nat.card (Away p (C.downstairs H)) ≡ Nat.card (Away p (C.downstairs (N i))) [MOD p^m]
  rw [Nat.card_congr (awayEquiv p (C.levelEquiv (N i) le).toAddEquiv)]
  exact torsion_test test (v.tower.2.1 i) (QuotientGroup.ker_mk' (N i)).ge
    (C.level (N i)) (v.unit i sub unit)

end NonNormalTower
