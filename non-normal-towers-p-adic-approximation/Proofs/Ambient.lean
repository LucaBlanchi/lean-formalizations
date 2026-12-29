module

public import Proofs.Uniform
public import Proofs.UniformCompact
public import Proofs.LocalizedResult

/-! Theorem 1 with all actions and all limits taken in the ambient
compact group, even when U is not normal. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Filter Topology

variable {U E A B R K : Type} [Group U] [Group E] [CommRing R] [Field K]
  [AddCommGroup A] [AddCommGroup B]

namespace Deck

variable [Module R A] [Module R B] (C : Deck E R A B) (ι : U →* E) (H : Subgroup U)

def pull : Deck U R A B where
  src := C.src.comp ι
  tgt := C.tgt.comp ι
  δ := C.δ
  equivariant u := C.equivariant (ι u)

def pullFixed (ρ : E →* Module.End R B) :
    linFixed ρ (H.map ι) ≃ₗ[R] linFixed (ρ.comp ι) H where
  toFun x := ⟨x.val,fun g hg => x.property _ ⟨g,hg,rfl⟩⟩
  invFun x := ⟨x.val,by rintro _ ⟨g,hg,rfl⟩; exact x.property g hg⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullEquiv : C.downstairs (H.map ι) ≃ₗ[R] (C.pull ι).downstairs H :=
  Submodule.Quotient.equiv _ _ (pullFixed ι H C.tgt) (by
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨pullFixed ι H C.src a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,⟨(pullFixed ι H C.src).symm a,rfl⟩,rfl⟩)

end Deck

variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  {p : ℕ} [hp : Fact p.Prime] {D : ℕ → Subgroup U}
  (ι : U →* E) (inj : Function.Injective ι)
  (basis : Descending (fun i => (D i).map ι))
  (f : Filtration p D) (idx : ∀ i, (D i).FiniteIndex)

def CompactEstimate (p : ℕ) [Fact p.Prime] (D : ℕ → Subgroup E)
    (b : Subgroup E → ℕ) (rate : ℕ → ℕ) :=
  ∃ x : ℤ_[p], (∀ d m, p^m ∣ rate d → ∀ H, Open H → H ≤ D d →
    (p:ℤ_[p])^m ∣ (b H : ℤ_[p])-x) ∧
    ∀ H : ℕ → Subgroup E, Descending H → Tendsto (fun i => (b (H i) : ℤ_[p])) atTop (𝓝 x)

include inj basis f idx

theorem ambient_rat [Module ℚ A] [Module ℚ B] (C : Deck E ℚ A B)
    (fin : ∀ i, FiniteDimensional ℚ (C.downstairs ((D i).map ι))) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank ℚ (C.downstairs H)) (fun d => p^d) := by
  apply compact_proof ι inj basis
  simpa only [fun H => (C.pullEquiv ι H).finrank_eq] using
    uniform_rat f idx (C.pull ι) (fun i => by
      have := fin i
      exact Module.Finite.equiv (C.pullEquiv ι (D i)))

theorem ambient_prime {ℓ : ℕ} [Fact ℓ.Prime] [Module (ZMod ℓ) A] [Module (ZMod ℓ) B]
    (ne : ℓ ≠ p) (C : Deck E (ZMod ℓ) A B)
    (fin : ∀ i, FiniteDimensional (ZMod ℓ) (C.downstairs ((D i).map ι))) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank (ZMod ℓ) (C.downstairs H))
      (fun d => orderOf (ℓ : ZMod (p^(d+1)))) := by
  apply compact_proof ι inj basis
  simpa only [fun H => (C.pullEquiv ι H).finrank_eq] using
    uniform_prime ne f idx (C.pull ι) (fun i => by
      have := fin i
      exact Module.Finite.equiv (C.pullEquiv ι (D i)))

theorem ambient_tor [Module R A] [Module R B] (C : Deck E R A B)
    (fin : ∀ i, Finite (Away p (C.downstairs ((D i).map ι)))) (unit : IsUnit (p:R)) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => Nat.card (Away p (C.downstairs H))) (fun d => p^(d+1)) := by
  apply compact_proof ι inj basis
  simpa only [fun H => Nat.card_congr (awayEquiv p (C.pullEquiv ι H).toAddEquiv)] using
    uniform_tor f idx (C.pull ι) (fun i => by
      have := fin i
      exact Finite.of_equiv _ (awayEquiv p (C.pullEquiv ι (D i)).toAddEquiv)) unit

end NonNormalTower
