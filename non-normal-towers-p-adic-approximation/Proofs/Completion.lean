module

public import Proofs.Discrete
public import Mathlib.Topology.Algebra.OpenSubgroup

/- The pro-p completion as the closure of the diagonal image in the
product of the discrete finite p-group quotients. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical

abbrev Test (p : ℕ) (Γ : Type) [Group Γ] := {N : Subgroup Γ // Basic p N}

variable {p : ℕ} {Γ : Type} [Group Γ]

instance (p : ℕ) (Γ : Type) [Group Γ] : Nonempty (Test p Γ) := ⟨⊤,Basic.top p⟩

instance (N : Test p Γ) : N.val.Normal := N.property.1

def DiscreteQuotient (N : Test p Γ) := Γ ⧸ N.val

instance (N : Test p Γ) : Group (DiscreteQuotient N) :=
  inferInstanceAs (Group (Γ ⧸ N.val))

instance (N : Test p Γ) : TopologicalSpace (DiscreteQuotient N) := ⊥

instance (N : Test p Γ) : DiscreteTopology (DiscreteQuotient N) := ⟨rfl⟩

instance (N : Test p Γ) : IsTopologicalGroup (DiscreteQuotient N) :=
  by infer_instance

instance [Fact p.Prime] (N : Test p Γ) : Finite (DiscreteQuotient N) := by
  have := N.property.finiteIndex
  exact inferInstanceAs (Finite (Γ ⧸ N.val))

def diagonalMap (p : ℕ) (Γ : Type) [Group Γ] : Γ →* ∀ N : Test p Γ, DiscreteQuotient N :=
  MonoidHom.pi fun N => QuotientGroup.mk' N.val

abbrev Completion (p : ℕ) (Γ : Type) [Group Γ] :=
  ↥(diagonalMap p Γ).range.topologicalClosure

instance (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] :
    CompactSpace (Completion p Γ) :=
  isCompact_iff_compactSpace.mp (diagonalMap p Γ).range.isClosed_topologicalClosure.isCompact

def embedding (p : ℕ) (Γ : Type) [Group Γ] : Γ →* Completion p Γ :=
  (diagonalMap p Γ).codRestrict _ (fun g =>
    (diagonalMap p Γ).range.le_topologicalClosure ⟨g,rfl⟩)

def eval (N : Test p Γ) : Completion p Γ →* DiscreteQuotient N where
  toFun x := x.val N
  map_mul' _ _ := rfl
  map_one' := rfl

lemma continuous_eval (N : Test p Γ) : Continuous (eval N) :=
  (continuous_apply _).comp continuous_subtype_val

lemma embedding_eq (N : Test p Γ) (g : Γ) : eval N (embedding p Γ g) = 1 ↔ g ∈ N.val :=
  QuotientGroup.eq_one_iff _

lemma eval_onto (N : Test p Γ) : Function.Surjective (eval N) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N.val (show Γ ⧸ N.val from x)
  exact ⟨embedding p Γ g,rfl⟩

lemma dense_embedding (p : ℕ) (Γ : Type) [Group Γ] : DenseRange (embedding p Γ) := by
  intro x
  rw [closure_subtype]
  have h : Subtype.val '' Set.range (embedding p Γ) = Set.range (diagonalMap p Γ) :=
    Set.range_comp _ _ |>.symm
  rw [h]
  exact x.property

lemma ker_open (N : Test p Γ) : IsOpen (eval N).ker.carrier :=
  (isOpen_discrete {1}).preimage (continuous_eval N)

lemma ker_comap (N : Test p Γ) : (eval N).ker.comap (embedding p Γ) = N.val :=
  SetLike.ext fun g => embedding_eq N g

lemma eval_separates (x : Completion p Γ) (h : ∀ N : Test p Γ, x ∈ (eval N).ker) :
    x = 1 := Subtype.ext (funext fun N => h N)

end NonNormalTower
