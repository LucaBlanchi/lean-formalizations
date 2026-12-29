module

public import Proofs.Coordinates
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.FreeAbelianGroup

/- Cells are numbered by the vertex *after* the t-edge in the path t,x^A.
Compare the two length-two and length-(A+1) paths x,t and t,x^A.
The column for t at v is e(x^(-A) t v) - e(t v), with either orientation.
The column for x at v is e(t v) - Σ_{j<A} e(x^(-j) v). -/
@[expose] public noncomputable section

namespace NonNormalTower.Mapping

open FreeAbelianGroup

variable {p A : ℕ} {Y M : Type} [AddCommGroup M] {α : Motion (Bg A) Y}

def vertical (α : Motion (Bg A) Y) (y : Y) : FreeAbelianGroup Y :=
  of (α (x A^A) y) - of y

def horizontal (α : Motion (Bg A) Y) (y : Y) : FreeAbelianGroup Y :=
  of (α (t A) y) - ∑ j ∈ Finset.range A, of (α ((x A)⁻¹ ^ j) y)

def coboundaries (α : Motion (Bg A) Y) : AddSubgroup (FreeAbelianGroup Y) :=
  AddSubgroup.closure (Set.range (vertical α) ∪ Set.range (horizontal α))

abbrev Cellular (α : Motion (Bg A) Y) := FreeAbelianGroup Y ⧸ coboundaries α

def gen (α : Motion (Bg A) Y) (y : Y) : Cellular α :=
  QuotientAddGroup.mk' (coboundaries α) (of y)

structure Solves (α : Motion (Bg A) Y) (f : Y → M) : Prop where
  vertical : ∀ y, f (α (x A^A) y) = f y
  horizontal : ∀ y, f (α (t A) y) = ∑ j ∈ Finset.range A, f (α ((x A)⁻¹ ^ j) y)

lemma gen_solves (α : Motion (Bg A) Y) : Solves α (gen α) := by
  constructor
  · intro y
    rw [gen,gen,← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (Or.inl ⟨y,rfl⟩))
  · intro y
    unfold gen
    rw [← map_sum,← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (Or.inr ⟨y,rfl⟩))

lemma Solves.annihilate {f : Y → M} (h : Solves α f) :
    coboundaries α ≤ (FreeAbelianGroup.lift f).ker := by
  rw [coboundaries,AddSubgroup.closure_le]
  rintro _ (⟨y,rfl⟩|⟨y,rfl⟩)
  · simp [AddMonoidHom.mem_ker,Mapping.vertical,h.vertical,-map_pow]
  · simp [AddMonoidHom.mem_ker,Mapping.horizontal,h.horizontal]

def Solves.extend {f : Y → M} (h : Solves α f) : Cellular α →+ M :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) h.annihilate

lemma Solves.extend_gen {f : Y → M} (h : Solves α f) (y : Y) :
    h.extend (gen α y) = f y :=
  FreeAbelianGroup.lift_apply_of f y

lemma ext {f g : Cellular α →+ M} (h : ∀ y, f (gen α y) = g (gen α y)) : f = g := by
  apply AddMonoidHom.ext
  intro u
  induction u using QuotientAddGroup.induction_on with
  | _ y =>
    have he : f.comp (QuotientAddGroup.mk' (coboundaries α)) =
        g.comp (QuotientAddGroup.mk' (coboundaries α)) := by
      ext z
      exact h z
    exact DFunLike.congr_fun he y

end NonNormalTower.Mapping
