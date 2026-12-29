module

public import Proofs.AllFinite
public import Proofs.ResidueFixed
public import Proofs.Uniform
import Mathlib.FieldTheory.Finite.Basic

/-! The transitive test implies congruences for all three invariants.
The rational case uses integral lattices, so no change of characteristics
or theorem on primes in progressions is needed. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Set

variable {E Q V A B R K : Type} [Group E] [Group Q] [Finite Q]
  [TopologicalSpace E] [IsTopologicalGroup E] [AddCommGroup V] [AddCommGroup A]
  [AddCommGroup B] [CommRing R] [Field K]
  {π : E →* Q} {N H : Subgroup E} {b q : ℕ}

omit [Finite Q] in
lemma test_on_image (test : ∀ L, Open L → points H L ≡ L.index [MOD b])
    (op : Open N) (ker : N ≤ π.ker) {X : Type} [Finite X] (α : Motion Q X) :
    (fixed α (H.map π)).ncard ≡ Nat.card X [MOD b] := by
  have eq : fixed α (H.map π) = fixed (α.comp π) H := by
    ext x
    constructor
    · exact fun h g hg => h _ ⟨g,hg,rfl⟩
    · rintro h _ ⟨g,hg,rfl⟩
      exact h g hg
  rw [eq]
  apply finite_of_test test _ op
  intro g hg
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (ker hg),map_one]

lemma rational_test [Module ℚ V] [FiniteDimensional ℚ V]
    (test : ∀ L, Open L → points H L ≡ L.index [MOD b]) (op : Open N) (ker : N ≤ π.ker)
    (ρ : Q →* Module.End ℚ V) (pos : q ≠ 0) (co : q.Coprime b)
    (other : (Nat.card (H.map π)).Coprime q) :
    finrank ℚ (linFixed ρ (H.map π)) ≡ finrank ℚ V [MOD orderOf (q : ZMod b)] := by
  obtain ⟨M,stable,hl,hl'⟩ := invariant_lattice ρ (H.map π)
  have size := residue_card M q
  have : Finite (residue M q) :=
    (Nat.card_pos_iff.mp (size.symm ▸ pow_pos (Nat.pos_of_ne_zero pos) _)).2
  have h : Nat.card (fixed (residueMove stable q) (H.map π)) ≡ Nat.card (residue M q) [MOD b] :=
    test_on_image test op ker _
  rw [fixed_reduction stable _ pos other,size,residue_card] at h
  exact dim_of_card co h

omit [Finite Q] in
lemma finite_test [Module K V] [Finite K] [FiniteDimensional K V]
    (test : ∀ L, Open L → points H L ≡ L.index [MOD b]) (op : Open N) (ker : N ≤ π.ker)
    (ρ : Q →* Module.End K V) (co : (Nat.card K).Coprime b) :
    finrank K (linFixed ρ (H.map π)) ≡ finrank K V [MOD orderOf (Nat.card K : ZMod b)] := by
  have : Finite V := Module.finite_of_finite K
  have h : Nat.card (linFixed ρ (H.map π)) ≡ Nat.card V [MOD b] :=
    test_on_image test op ker (forget ρ)
  apply dim_of_card co
  rwa [←Module.natCard_eq_pow_finrank,←Module.natCard_eq_pow_finrank]

lemma torsion_test [Module R A] [Module R B] {p : ℕ}
    (test : ∀ L, Open L → points H L ≡ L.index [MOD b]) (op : Open N) (ker : N ≤ π.ker)
    (C : Deck Q R A B) [Finite (Away p C.upstairs)] (unit : IsUnit (Nat.card (H.map π) : R)) :
    Nat.card (Away p (C.downstairs (H.map π))) ≡ Nat.card (Away p C.upstairs) [MOD b] := by
  rw [C.tor_transfer unit]
  apply finite_of_test test _ op
  intro g hg
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (ker hg),map_one]

end NonNormalTower
