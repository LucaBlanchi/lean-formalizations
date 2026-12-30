module
public import Proofs.Reconstruct.Elementary

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G : Type} [Group G] {p s : ℕ} [Fact p.Prime]

theorem generators {V : Type} [CommGroup V] [Finite V] [Module (ZMod p) (Additive V)]
    (q : G →* V) (hq : Surjective q) (size : Nat.card V ≤ p^s) :
    ∃ x : Fin s → G, Surjective (q.comp (FreeGroup.lift x)) := by
  let d := Module.finrank (ZMod p) (Additive V)
  have h : d ≤ s := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    ((rankCard V (p := p)).symm.le.trans size)
  let b := Module.finBasis (ZMod p) (Additive V)
  choose x hx using fun i : Fin s => hq (if hi : i.val < d then
      (b ⟨i.val,hi⟩).toMul else 1)
  let m := q.comp (FreeGroup.lift x)
  let W := AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup m.range)
  have full : ⊤ ≤ W := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (b i).toMul ∈ m.range
    exact ⟨FreeGroup.of (Fin.castLE h i), by simp [m,hx, d,i.isLt]⟩
  exact ⟨x, fun v => show v ∈ m.range from full (show Additive.ofMul v ∈ ⊤ from trivial)⟩

abbrev coset (G : Type) [Group G] := QuotientGroup.mk' (Subgroup.center G)

theorem spanning [Finite G] (cl : commutator G ≤ Subgroup.center G)
    (exp : ∀ a : G, a ^ p = 1) (size : Nat.card (G ⧸ Subgroup.center G) ≤ p^s) :
    ∃ x : Fin s → G, Surjective ((coset G).comp (FreeGroup.lift x)) := by
  let V := G ⧸ Subgroup.center G
  let _ : CommGroup V :=
    { (inferInstance : Group (G ⧸ Subgroup.center G)) with
      mul_comm := isMulCommutative_iff.mp
        (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr cl) }
  have e : ∀ a : V, a ^ p = 1 := by
    intro a
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) a
    rw [← map_pow,exp,map_one]
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (killed e)
  exact generators (V := V) (p := p) (coset G) (QuotientGroup.mk'_surjective _) size

end WordTests.Reconstruct
