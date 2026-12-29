module
public import Proofs.Slice
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
namespace WordTests
variable {G : Type} [Group G]

structure Irrep (G : Type) [Group G] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [fd : FiniteDimensional ℂ V]
  ρ : Representation ℂ G V
  irred : ρ.IsIrreducible

attribute [instance] Irrep.add Irrep.mod Irrep.fd Irrep.irred

def FaithfulTuple (r : ℕ) (Q : Type) [Group Q] :=
  ∃ p : Fin r → Irrep Q, ∀ g, (∀ i, (p i).ρ g = 1) → g = 1

variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

theorem sub_nontriv [Nontrivial V] : Nontrivial (Subrepresentation ρ) := by
  refine ⟨⊥,⊤,fun e => ?_⟩
  exact bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule e)

theorem rep_nontriv [ρ.IsIrreducible] : Nontrivial V := by
  by_contra! h
  have eq : (⊥ : Subrepresentation ρ) = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    ext x; simp [Subsingleton.elim x 0]
  exact bot_ne_top eq

def Detects (T : Normal G → Prop) (p : Irrep G) :=
  ∀ N, T N → ¬∀ n : N.val, p.ρ n.val = 1

def FixedFree (T : Normal G → Prop) :=
  ∀ N, T N → ∀ v, (∀ n : N.val, ρ n.val v = v) → v = 0

theorem has_irrep (T : Normal G → Prop) (d : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = d → FixedFree ρ T →
      ∃ p : Irrep G, Detects T p := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ _ ρ hd free
    let := sub_nontriv ρ
    by_cases h : ∀ A : Subrepresentation ρ, A = ⊥ ∨ A = ⊤
    · refine ⟨{ V := V, ρ := ρ, irred := ⟨h⟩ },?_⟩
      intro N hn killed
      change ∀ n : N.val, ρ n.val = 1 at killed
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      exact hv (free N hn v (fun n => by rw [killed]; rfl))
    push Not at h
    obtain ⟨A,hb,ht⟩ := h
    have hab : A.toSubmodule ≠ ⊥ := fun e => hb (Subrepresentation.toSubmodule_injective e)
    have hat : A.toSubmodule ≠ ⊤ := fun e => ht (Subrepresentation.toSubmodule_injective e)
    let := Submodule.nontrivial_iff_ne_bot.mpr hab
    refine ih _ ((Submodule.finrank_lt hat).trans_eq hd) _ A.toRepresentation rfl ?_
    intro N hn v hv
    exact Subtype.ext (free N hn v.val (fun n => congrArg Subtype.val (hv n)))

end WordTests
