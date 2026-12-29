module

public import Proofs.Finiteness

/-! No dimensions, transfer, normal limits or finiteness of torsion
are assumed in the cellular statements. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Cells

variable {U E I J K : Type} [Group U] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] {p : ℕ} [Fact p.Prime] [Finite J]
  {D : ℕ → Subgroup U} (ι : U →* E) (inj : Function.Injective ι)
  (basis : Descending (fun i => (D i).map ι))
  (f : Filtration p D)

include inj basis in
lemma ambient_index (i : ℕ) : (D i).FiniteIndex := by
  have := (Open.index (basis.2.1 i))
  have eq : ((D i).map ι).comap ι = D i := by
    ext x
    exact ⟨fun ⟨y,hy,he⟩ => inj he ▸ hy,fun h => ⟨x,h,rfl⟩⟩
  rw [←eq]; infer_instance

omit [Finite J] in
lemma full_transport {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (inv : Inverted p R) (e : A ≃ₗ[R] B) :
    Nat.card (Submodule.torsion R A) = Nat.card (Submodule.torsion R B) :=
  Nat.card_congr (((fullTor inv).trans (awayEquiv p e.toAddEquiv)).trans (fullTor inv).symm)

include inj basis f

theorem cover_rat_proof (W : Window E ℚ I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank ℚ (W.cohomology H)) (fun d => p^d) := by
  simpa only [fun H => (W.coverEquiv H).finrank_eq] using
    ambient_rat ι inj basis f (ambient_index ι inj basis) W.deck (fun i => by
      have := Open.index (basis.2.1 i)
      exact W.finite_downstairs _)

theorem cover_prime_proof {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ p) (W : Window E (ZMod ℓ) I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank (ZMod ℓ) (W.cohomology H))
      (fun d => orderOf (ℓ : ZMod (p^(d+1)))) := by
  simpa only [fun H => (W.coverEquiv H).finrank_eq] using
    ambient_prime ι inj basis f (ambient_index ι inj basis) ne W.deck (fun i => by
      have := Open.index (basis.2.1 i)
      exact W.finite_downstairs _)

theorem cover_tor_aux {R : Type} [CommRing R] (inv : Inverted p R) (W : Window E R I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => Nat.card (Submodule.torsion R (W.cohomology H))) (fun d => p^(d+1)) := by
  have := ring_noeth inv
  simpa only [fun H => full_transport inv (W.coverEquiv H)] using
    local_ambient_proof inv ι inj basis f (ambient_index ι inj basis) W.deck (fun i => by
      have := Open.index (basis.2.1 i)
      have := W.finite_downstairs ((D i).map ι)
      exact tor_finite inv)

theorem cover_tor_proof (W : Window E (integerAway p) I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => Nat.card (Submodule.torsion (integerAway p) (W.cohomology H)))
      (fun d => p^(d+1)) := by
  exact cover_tor_aux ι inj basis f away_local W

end NonNormalTower
