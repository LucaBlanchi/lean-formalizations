module
public import Proofs.Assemble
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}

abbrev Proper (H : Type) [Group H] := {U : Subgroup H // U ≠ ⊤}
abbrev Label (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :=
  {A : Submodule (ZMod p) (K × K) // A ≠ ⊤} × AddSubgroup (Z p)
def idx (U : Proper (D.G d)) : Label p K :=
  (⟨image U.val,image_proper U.property⟩,cut U.val)

theorem slice_proper {A : Submodule (ZMod p) (K × K)} (ha : A ≠ ⊤)
    {B : AddSubgroup (Z p)} (U : slice D d A B) : U.val ≠ ⊤ := by
  intro h; apply ha; rw [← U.property.1,h]
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := π_surj (D := D) (d := d) x
  exact ⟨y,Subgroup.mem_top _,rfl⟩

def identify (D : Data p K) (d : K) (l : Label p K) :
    {U : Proper (D.G d) // idx U = l} ≃ slice D d l.1.val l.2 where
  toFun U := ⟨U.val.val,congrArg (fun l : Label p K => l.1.val) U.property,congrArg Prod.snd U.property⟩
  invFun U := ⟨⟨U.val,slice_proper l.1.property U⟩,Prod.ext (Subtype.ext U.property.1) U.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rawMatch (D : Data p K) (d e : K) :
    ∃ F : Proper (D.G d) ≃ Proper (D.G e), ∀ U, Similar U.val (F U).val ∧
      Nat.card (Subgroup.normalizer (U.val : Set (D.G d))) =
        Nat.card (Subgroup.normalizer ((F U).val : Set (D.G e))) := by
  let T (l : Label p K) := (fit_exists D d e l.1.property l.2).some
  let E (l : Label p K) := (identify D d l).trans ((T l).transfer.trans (identify D e l).symm)
  exact ⟨Equiv.ofFiberEquiv E,fun U =>
    (T (idx U)).similar (identify D d (idx U) ⟨U,rfl⟩)⟩

