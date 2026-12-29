module

public import Proofs.CellularEstimates

/-! Section 3 on the cellular window. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Cells

variable {E I J K : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] {p : ℕ} [Fact p.Prime] [Finite J]
  {N : ℕ → Subgroup E}

theorem cell_rat_test (v : VirtualBasis p N) (fg : DenseFG E) (W : Window E ℚ I J K) :
    TestLimit p (fun H => finrank ℚ (W.cohomology H)) := by
  simpa only [fun H => (W.coverEquiv H).finrank_eq] using
    rat_test_proof v fg W.deck (fun i => by
      have := Open.index (v.tower.2.1 i)
      exact W.finite_downstairs _)

theorem cell_fin_test {L : Type} [Field L] [Finite L]
    (v : VirtualBasis p N) (fg : DenseFG E) (W : Window E L I J K)
    (co : (Nat.card L).Coprime p) (unit : IsUnit (p:L)) :
    TestLimit p (fun H => finrank L (W.cohomology H)) := by
  simpa only [fun H => (W.coverEquiv H).finrank_eq] using
    finite_test_proof v fg W.deck (fun i => by
      have := Open.index (v.tower.2.1 i)
      exact W.finite_downstairs _) co unit

theorem cell_tor_aux {R : Type} [CommRing R] (inv : Inverted p R)
    (v : VirtualBasis p N) (fg : DenseFG E) (W : Window E R I J K) :
    TestLimit p (fun H => Nat.card (Submodule.torsion R (W.cohomology H))) := by
  have := ring_noeth inv
  simpa only [fun H => full_transport inv (W.coverEquiv H)] using
    local_test_proof inv v fg W.deck (fun i => by
      have := Open.index (v.tower.2.1 i)
      have := W.finite_downstairs (N i)
      exact tor_finite inv)

theorem cell_tor_test (v : VirtualBasis p N) (fg : DenseFG E) (W : Window E (integerAway p) I J K) :
    TestLimit p (fun H => Nat.card (Submodule.torsion (integerAway p) (W.cohomology H))) := by
  exact cell_tor_aux away_local v fg W

end NonNormalTower
