module

public import Proofs.Geo.Length

/-! Changing coefficients on relative cycles and boundaries. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {S : Type*} [CommRing S] (φ : R →+* S)

def change (φ : R →+* S) : Chains R X m →+ Chains S X m :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

@[simp] lemma change_apply (c : Chains R X m) (x : X _⦋m⦌) : change φ c x = φ (c x) := rfl

@[simp] lemma change_smul (c : Chains R X m) (r : R) :
    change φ (r • c) = φ r • change φ c := by ext;simp

@[simp] lemma change_single (x : X _⦋m⦌) (r : R) :
    change φ (Finsupp.single x r) = Finsupp.single x (φ r) := by
  ext y
  by_cases e : x = y <;> simp [e]

lemma change_bd (x : X _⦋m+1⦌) : change φ (boundary R x) = boundary S x := by
  simp [boundary]

lemma change_sub {c : Chains R X m} (e : c ∈ subchains R A m) :
    change φ c ∈ subchains S A m := by
  induction e using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,g,rfl⟩ := hx
    rw [change_single,map_one]
    exact Submodule.subset_span ⟨x,g,rfl⟩
  | zero => simp
  | add x y _ _ u v => rw [map_add];exact Submodule.add_mem _ u v
  | smul a x _ u => rw [change_smul];exact Submodule.smul_mem _ _ u

lemma change_rel {c : Chains R X m} (e : c ∈ relations R A m) :
    change φ c ∈ relations S A m := by
  obtain ⟨x,h,y,g,rfl⟩ := Submodule.mem_sup.mp e
  rw [map_add]
  apply Submodule.add_mem _ (Submodule.mem_sup_left (change_sub φ h))
  apply Submodule.mem_sup_right
  clear e
  induction g using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    rw [change_bd]
    exact Submodule.subset_span ⟨x,rfl⟩
  | zero => simp
  | add x y _ _ u v => rw [map_add];exact Submodule.add_mem _ u v
  | smul a x _ u => rw [change_smul];exact Submodule.smul_mem _ _ u

lemma change_linear (c : Chains R X (m+1)) :
    change φ (Finsupp.linearCombination R (boundary (n:=m) R) c) =
      Finsupp.linearCombination S (boundary (n:=m) S) (change φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ u v => simp [u,v]
  | single x r => simp [change_bd]

lemma change_cycle {c : Chains R X m} (e : RelativeCycle A c) :
    RelativeCycle A (change φ c) := by
  cases m with
  | zero => trivial
  | succ n =>
    rw [←mem_cycles,cycles,Submodule.mem_comap,←change_linear]
    exact change_sub φ ((mem_cycles A c).mpr e)

end Profile

end CapVolume
