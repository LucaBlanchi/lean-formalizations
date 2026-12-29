module

public import Proofs.DeckQuotient
public import Proofs.Rational

/-! Compare the two cohomology groups at a single covering step. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Set

variable {U Q A B R K : Type} [Group U] [Group Q] [CommRing R] [Field K]
  [AddCommGroup A] [AddCommGroup B] {D : ℕ → Subgroup U} {p d : ℕ}
  {H : Subgroup U} {π : U →* Q}

lemma comp_through [Module R B] (through : ∃ t, D t ≤ π.ker) (ρ : Q →* Module.End R B) :
    ∃ t, ∀ h ∈ D t, ρ.comp π h = 1 := by
  obtain ⟨t,level⟩ := through
  exact ⟨t,fun h hh => by rw [MonoidHom.comp_apply,show π h = 1 from level hh,map_one]⟩

lemma Deck.dim_transfer [Module K A] [Module K B] (C : Deck Q K A B) [Finite Q]
    (unit : IsUnit (Nat.card (H.map π) : K)) :
    finrank K (C.downstairs (H.map π)) = finrank K (linFixed (C.action.comp π) H) := by
  rw [(C.transfer (H.map π) unit).finrank_eq,linFixed_image]

lemma Deck.tor_transfer [Module R A] [Module R B] (C : Deck Q R A B) [Finite Q]
    (unit : IsUnit (Nat.card (H.map π) : R)) :
    Nat.card (Away p (C.downstairs (H.map π))) =
      (fixed ((awayAction p C.action).comp π) H).ncard :=
  Nat.card_congr ((awayEquiv p (C.transfer (H.map π) unit).toAddEquiv).trans
    (fixedAway p C.action π H))

lemma rational_step [Module ℚ A] [Module ℚ B] [Finite Q] [Fact p.Prime] (f : Filtration p D)
    (deep : H ≤ D d) (through : ∃ t, D t ≤ π.ker)
    (C : Deck Q ℚ A B) [FiniteDimensional ℚ C.upstairs] :
    finrank ℚ (C.downstairs (H.map π)) ≡ finrank ℚ C.upstairs [MOD Nat.totient (p^(d+1))] := by
  rw [C.dim_transfer (f.image_unit through H (isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)))]
  exact rational_proof f deep _ (comp_through through _)

lemma ffield_step [Module K A] [Module K B] [Finite Q] [Finite K] [Fact p.Prime]
    (f : Filtration p D) (deep : H ≤ D d) (through : ∃ t, D t ≤ π.ker)
    (C : Deck Q K A B) [FiniteDimensional K C.upstairs]
    (co : (Nat.card K).Coprime p) (hp : IsUnit (p:K)) :
    finrank K (C.downstairs (H.map π)) ≡ finrank K C.upstairs
      [MOD orderOf (Nat.card K : ZMod (p^(d+1)))] := by
  rw [C.dim_transfer (f.image_unit through H hp)]
  exact ffield_proof f deep _ (comp_through through _) co

lemma torsion_step [Module R A] [Module R B] [Finite Q] [Fact p.Prime]
    (f : Filtration p D) (deep : H ≤ D d) (through : ∃ t, D t ≤ π.ker)
    (C : Deck Q R A B) [Finite (Away p C.upstairs)] (hp : IsUnit (p:R)) :
    Nat.card (Away p (C.downstairs (H.map π))) ≡ Nat.card (Away p C.upstairs)
      [MOD p^(d+1)] := by
  rw [C.tor_transfer (f.image_unit through H hp)]
  apply fixed_proof f deep
  obtain ⟨t,level⟩ := through
  refine ⟨t,fun h hh => MonoidHom.mem_ker.mpr ?_⟩
  rw [MonoidHom.comp_apply,show π h = 1 from level hh,map_one]

end NonNormalTower
