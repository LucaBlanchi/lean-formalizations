module

public import Proofs.NormalBasis

/-! The canonical p-adic cardinality exists before choosing a test
sequence. The criterion therefore need only mention convergence. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {E : Type} [Group E] [TopologicalSpace E] {p : ℕ} [Fact p.Prime]

def Converges (p : ℕ) [Fact p.Prime] (H : ℕ → Subgroup E) :=
  ∀ (I : Type) (L : I → Subgroup E), Admissible L →
    Tendsto (fun n => ∑' i, (points (H n) (L i) : ℤ_[p])) atTop
      (𝓝 (∑' i, ((L i).index : ℤ_[p])))

variable [IsTopologicalGroup E] [CompactSpace E]

theorem cardinality_proof (ve : Virtual p E) (fg : DenseFG E) :
    (∀ (I : Type) (L : I → Subgroup E), Admissible L →
      Summable (fun i => ((L i).index : ℤ_[p]))) ∧
    ∀ H : ℕ → Subgroup E, (∀ i, Open (H i)) → (Converges p H ↔ TransitiveTest p H) := by
  obtain ⟨N,v⟩ := virtual_basis_proof ve fg
  have sm (I : Type) (L : I → Subgroup E) (a : Admissible L) :
      Summable (fun i => ((L i).index : ℤ_[p])) := by
    obtain ⟨x,hx,_⟩ := test_suffices v.tower.2.1 (v.tests fg) I L a
    exact hx.summable
  refine ⟨sm,?_⟩
  intro H op
  rw [←criterion_proof fg op]
  constructor
  · intro h I L a
    exact ⟨_,(sm I L a).hasSum,h I L a⟩
  · intro h I L a
    obtain ⟨x,hx,ht⟩ := h I L a
    rw [hx.tsum_eq]
    exact ht

end NonNormalTower
