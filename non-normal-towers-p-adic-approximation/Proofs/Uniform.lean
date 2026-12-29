module

public import Proofs.DeckRestriction
public import Proofs.UniformStage
public import Proofs.UniformLimit
public import Proofs.OrderGrowth

/-! The three estimates of Theorem 1 for the cohomology of invariants
of an arbitrary complex. The limit and the transfer are both proved. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {U A B R K : Type} [Group U] [CommRing R] [Field K]
  [AddCommGroup A] [AddCommGroup B] {D : ℕ → Subgroup U} {p : ℕ} [Fact p.Prime]

lemma from_common_cover (f : Filtration p D)
    (b : Subgroup U → ℕ) (rate : ℕ → ℕ) (unbounded : ∀ m, ∃ d, p^m ∣ rate d)
    (cmp : ∀ i d H, D i ≤ H → H ≤ D d → b H ≡ b (D i) [MOD rate d]) :
    Approximates p D b rate := by
  apply continuous_limit D f.shrink b rate unbounded
  rintro d H K ⟨i,hi⟩ ⟨j,hj⟩ hd kd
  exact (cmp (max i j) d H ((f.shrink (le_max_left i j)).trans hi) hd).trans
    (cmp (max i j) d K ((f.shrink (le_max_right i j)).trans hj) kd).symm

lemma level_kernel (i : ℕ) [(D i).Normal] :
    ∃ t, D t ≤ (QuotientGroup.mk' (D i)).ker :=
  ⟨i,fun x hx => MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff x).mpr hx)⟩

theorem uniform_rat [Module ℚ A] [Module ℚ B] (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U ℚ A B)
    (fin : ∀ i, FiniteDimensional ℚ (C.downstairs (D i))) :
    Approximates p D (fun H => finrank ℚ (C.downstairs H)) (fun d => p^d) := by
  refine from_common_cover f _ _ (fun m => ⟨m,dvd_refl _⟩) ?_
  intro i d H le deep
  have := idx i
  have := f.normal_level i
  have : FiniteDimensional ℚ (C.level (D i)).upstairs := fin i
  have h := rational_step f deep (level_kernel i) (C.level (D i))
  rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime)] at h
  change finrank ℚ (C.downstairs H) ≡ finrank ℚ (C.downstairs (D i)) [MOD p^d]
  rw [(C.levelEquiv (D i) le).finrank_eq]
  exact h.of_dvd (dvd_mul_right _ _)

theorem uniform_finite [Module K A] [Module K B] [Finite K] (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U K A B)
    (fin : ∀ i, FiniteDimensional K (C.downstairs (D i)))
    (co : (Nat.card K).Coprime p) (hp : IsUnit (p:K)) :
    Approximates p D (fun H => finrank K (C.downstairs H))
      (fun d => orderOf (Nat.card K : ZMod (p^(d+1)))) := by
  refine from_common_cover f _ _ (ord_eventually Finite.one_lt_card co) ?_
  intro i d H le deep
  have := idx i
  have := f.normal_level i
  have : FiniteDimensional K (C.level (D i)).upstairs := fin i
  change finrank K (C.downstairs H) ≡ finrank K (C.downstairs (D i)) [MOD _]
  rw [(C.levelEquiv (D i) le).finrank_eq]
  exact ffield_step f deep (level_kernel i) (C.level (D i)) co hp

theorem uniform_prime {ℓ : ℕ} [Fact ℓ.Prime] [Module (ZMod ℓ) A] [Module (ZMod ℓ) B]
    (ne : ℓ ≠ p) (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U (ZMod ℓ) A B)
    (fin : ∀ i, FiniteDimensional (ZMod ℓ) (C.downstairs (D i))) :
    Approximates p D (fun H => finrank (ZMod ℓ) (C.downstairs H))
      (fun d => orderOf (ℓ : ZMod (p^(d+1)))) := by
  have co : ℓ.Coprime p := (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mpr ne
  simpa only [Nat.card_zmod] using uniform_finite f idx C fin (by rwa [Nat.card_zmod])
    ((ZMod.isUnit_iff_coprime p ℓ).mpr co.symm)

theorem uniform_tor [Module R A] [Module R B] (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U R A B)
    (fin : ∀ i, Finite (Away p (C.downstairs (D i)))) (hp : IsUnit (p:R)) :
    Approximates p D (fun H => Nat.card (Away p (C.downstairs H))) (fun d => p^(d+1)) := by
  refine from_common_cover f _ _ (fun m => ⟨m,pow_dvd_pow _ (Nat.le_succ _)⟩) ?_
  intro i d H le deep
  have := idx i
  have := f.normal_level i
  have : Finite (Away p (C.level (D i)).upstairs) := fin i
  change Nat.card (Away p (C.downstairs H)) ≡ Nat.card (Away p (C.downstairs (D i))) [MOD _]
  rw [Nat.card_congr (awayEquiv p (C.levelEquiv (D i) le).toAddEquiv)]
  exact torsion_step f deep (level_kernel i) (C.level (D i)) hp

end NonNormalTower
