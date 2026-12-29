module

public import Proofs.Lattice
public import Proofs.NoCollapse
public import Mathlib.GroupTheory.FinitelyPresentedGroup

@[expose] public noncomputable section

namespace FoxPolytopes

variable {A H : Type} [Group A] [CommGroup H]

/-- The properties of the extra two-cell used to prescribe the Newton polytope. -/
def Good (π : A →* H) (V : Finset H) (l : List (A × Bool)) :=
  total l = 1 ∧
  (∀ (g : Free A) (n : ℕ), relator l = g^n → n = 1) ∧ notFactor (relator l) ∧
  Function.LeftInverse (retract l) (base l) ∧
  AbelianMap (π.comp (retract l)) ∧
  (∃ g : Free A, read (cycle l) = g⁻¹ * relator l * g) ∧
  30 ≤ (cycle l).length ∧ reduced (cycle l) ∧ small (cycle l) ∧
  (∃ d, IsFox (quotient l) d) ∧
  ∀ d, IsFox (quotient l) d → Exact (π.comp (retract l)) V (d (relator l))

theorem abstract_realization [IsMulTorsionFree H] (π : A →* H)
    (hπ : AbelianMap π) (c : A) (hc : π c = 1) (hi : Function.Injective (fun n : ℕ => c^n))
    (V : Finset H) (hV : 2 ≤ V.card) : ∃ l, Good π V l := by
  obtain ⟨l,hl⟩ := labels (π:=π) ⟨hπ.1,c,hc,hi⟩ V hV
  have ht := hl.2.2.1
  obtain ⟨g,hg⟩ := conjugate (l:=l) (by intro h; have := hl.1; simp [h] at this)
  refine ⟨l,ht,nonpower ht,not_in_factor hV hl,ret_base l,abelian_inherited ht hπ,
    ⟨_,hg⟩,?_,cycle_reduced hl.2.1,short_pieces hl.1 hl.2.1,
    exists_fox _,fun _ hd => support_formula hl hd⟩
  rw [cycles_length]
  have := hl.1
  omega

lemma finite_model (ι : Type) [Finite ι] : Group.IsFinitelyPresented (Model ι) := by
  have hs : (relations ι).Finite := (Set.finite_range _).insert _
  let : Finite (relations ι) := hs
  infer_instance

lemma finite_final {ι : Type} [Finite ι] (l : List (Model ι × Bool)) :
    Group.IsFinitelyPresented (Final l) := by
  let := finite_model ι
  exact Group.IsFinitelyPresented.quotient (Kernel l) ⟨_,Set.finite_singleton _,rfl⟩

theorem concrete_realization (ι : Type) [Fintype ι] (V : Finset (Lattice ι)) (hV : 2 ≤ V.card) :
    AbelianMap (coord ι) ∧ Group.IsFinitelyPresented (Model ι) ∧
    ∃ l, Good (coord ι) V l ∧ Group.IsFinitelyPresented (Final l) := by
  let L := modelLifts ι
  obtain ⟨l,hl⟩ := abstract_realization _ (coord_abelian ι) L.c L.invisible L.infinite V hV
  exact ⟨coord_abelian ι,finite_model ι,l,hl,finite_final l⟩

end FoxPolytopes
