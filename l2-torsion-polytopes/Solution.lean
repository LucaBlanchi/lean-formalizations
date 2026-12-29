module

public import Proofs

@[expose] public noncomputable section

namespace FoxPolytopes

open Monoid Classical List

variable {A G H : Type} [Group A] [Group G] [CommGroup H]

/-- §3. Abstract criterion for a group mapping onto its torsion-free abelianization. -/
theorem general_support [IsMulTorsionFree H] (π : A →* H)
    (hπ : AbelianMap π) (c : A) (hc : π c = 1) (hi : Function.Injective (fun n : ℕ => c^n))
    (V : Finset H) (hV : 2 ≤ V.card) : ∃ l, Good π V l := by
  exact abstract_realization π hπ c hc hi V hV

/-- §3. The algebraic core of Lemma 2 in rank card ι + 1. -/
theorem prescribe_support (ι : Type) [Fintype ι] (V : Finset (Lattice ι)) (hV : 2 ≤ V.card) :
    AbelianMap (coord ι) ∧ Group.IsFinitelyPresented (Model ι) ∧
    ∃ l, Good (coord ι) V l ∧ Group.IsFinitelyPresented (Final l) := by
  exact concrete_realization ι V hV

/-- §3. Uniform number of generators and relators, independent of the prescribed support. -/
theorem presentation_bound {ι : Type} [Fintype ι] (l : List (Model ι × Bool)) :
    Fintype.card (Letters ι) = Fintype.card ι + 3 ∧
    ∃ S : Set (FreeGroup (Letters ι)), S.Finite ∧ S.ncard ≤ Fintype.card ι + 2 ∧
      Nonempty (Final l ≃* PresentedGroup S) := by
  exact size_bound l

/-- §4. Arbitrary projected supports of elements of augmentation one. -/
theorem handle_coefficient (π : G →* H) (hπ : Function.Surjective π)
    (V : Finset H) (hV : V.Nonempty) :
    ∃ q, Exact π V q := by
  exact unit_proof π hπ V hV

end FoxPolytopes
