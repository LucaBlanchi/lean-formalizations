module

public import Proofs

@[expose] public noncomputable section
attribute [local instance] NonNormalTower.ringIdSurj

namespace NonNormalTower

open Classical Monoid Filter Topology Module

open Mapping

/-- §4. Residual p and the faithful map into the full pro-p completion. -/
theorem residual_p (p : ℕ) [Fact p.Prime] :
    Residual p (GroupAt p) ∧ Function.Injective (embedding p (GroupAt p)) := by
  exact residual_proof p

/-- §4. Even the vertical edge component detects every finite 2-cycle upstairs. -/
theorem vertical_injective (p : ℕ) [Fact p.Prime]
    (c : ∀ _i : Roles p, GroupAt p → ℤ)
    (hs : ∀ i, (Function.support (c i)).Finite)
    (hc : ∀ i g, c i (stepCircle p i*g) - c i g = 0) : c = 0 := by
  exact acyclic_proof p c hs hc

/-- Theorem 2, normal limits in the integral cellular model. -/
theorem normal_limits (p : ℕ) [Fact p.Prime] (N : ℕ → Subgroup (G p))
    (h : Descending N) (hn : ∀ i, (N i).Normal) :
    Tendsto (fun i => (b p (N i) : ℤ_[p])) atTop (𝓝 0) ∧
    Tendsto (fun i => (T p (N i) : ℤ_[p])) atTop (𝓝 1) := by
  exact normal_final p N h hn

/-- §4. Arbitrary varying targets at precision p^(i+1). -/
theorem varying_targets (p : ℕ) [Fact p.Prime] (x y : ℕ → ℤ_[p])
    (hy : ∀ i, PrincipalUnit (y i)) :
    ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧ ∀ i,
      PadicInt.toZModPow (i+1) (b p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (x i) ∧
      PadicInt.toZModPow (i+1) (T p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (y i) := by
  exact varying_final p x y hy

/-- Theorem 2. Full simultaneous limit spectrum on descending open towers,
with cyclic refinements of cofinal normal subgroups attaining all pairs. -/
theorem simultaneous_prescription (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    ((∃ H : ℕ → Subgroup (G p), Descending H ∧
      Tendsto (fun i => (b p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (T p (H i) : ℤ_[p])) atTop (𝓝 y)) ↔ PrincipalUnit y) ∧
    (PrincipalUnit y → ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧
      Tendsto (fun i => (b p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (T p (H i) : ℤ_[p])) atTop (𝓝 y)) := by
  exact limits_final p x y

/-- Section 2, the finite-set congruence. -/
theorem finite_set_bound {U X : Type} [Group U] {p d : ℕ} {D : ℕ → Subgroup U} {H : Subgroup U} [Finite X] [Fact p.Prime] (f : Filtration p D)
    (deep : H ≤ D d) (ρ : Motion U X) (through : ∃ t, D t ≤ ρ.ker) :
    (fixed ρ H).ncard ≡ Nat.card X [MOD p^(d+1)] := by
  exact fixed_proof f deep ρ through

section
variable {U A B R : Type} [Group U] [CommRing R] [AddCommGroup A] [AddCommGroup B] {D : ℕ → Subgroup U} {p : ℕ} [Fact p.Prime]
open Module

/-- Theorem 1, rational Betti numbers. -/
theorem rational_approximation [Module ℚ A] [Module ℚ B] (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U ℚ A B)
    (fin : ∀ i, FiniteDimensional ℚ (C.downstairs (D i))) :
    Approximates p D (fun H => finrank ℚ (C.downstairs H)) (fun d => p^d) := by
  exact uniform_rat f idx C fin

/-- Theorem 1, Betti numbers modulo a distinct prime. -/
theorem prime_approximation {ℓ : ℕ} [Fact ℓ.Prime] [Module (ZMod ℓ) A] [Module (ZMod ℓ) B]
    (ne : ℓ ≠ p) (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U (ZMod ℓ) A B)
    (fin : ∀ i, FiniteDimensional (ZMod ℓ) (C.downstairs (D i))) :
    Approximates p D (fun H => finrank (ZMod ℓ) (C.downstairs H))
      (fun d => orderOf (ℓ : ZMod (p^(d+1)))) := by
  exact uniform_prime ne f idx C fin

/-- Theorem 1, prime-to-p torsion. -/
theorem torsion_approximation [Module R A] [Module R B] (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U R A B)
    (fin : ∀ i, Finite (Away p (C.downstairs (D i)))) (hp : IsUnit (p:R)) :
    Approximates p D (fun H => Nat.card (Away p (C.downstairs H))) (fun d => p^(d+1)) := by
  exact uniform_tor f idx C fin hp

/-- Theorem 1, passage to all descending open chains in an ambient compact group. -/
theorem compact_descent {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (b : Subgroup E → ℕ) {rate : ℕ → ℕ}
    (h : Approximates p D (fun H => b (H.map ι)) rate) :
    ∃ x : ℤ_[p], (∀ d m, p^m ∣ rate d → ∀ H, Open H → H ≤ (D d).map ι →
      (p:ℤ_[p])^m ∣ (b H : ℤ_[p])-x) ∧
      ∀ H : ℕ → Subgroup E, Descending H → Tendsto (fun i => (b (H i) : ℤ_[p])) atTop (𝓝 x) := by
  exact compact_proof ι inj basis b h

end

/-- Section 2, rank of the torus summands at cyclic depth n. -/
theorem sharp_rank (p : ℕ) [hp : Fact p.Prime] :
    let b := fun n => Module.finrank ℤ (CellH (torus p n))
    Tendsto (fun n => (b n : ℤ_[p])) atTop (𝓝 0) ∧
      ∀ d, (p:ℤ_[p])^d ∣ (b d : ℤ_[p]) ∧ ¬(p:ℤ_[p])^(d+1) ∣ (b d : ℤ_[p]) := by
  exact rat_example p

/-- Section 2, integral matrix with the required jump in nullity. -/
theorem sharp_prime {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) (d : ℕ) :
    ∃ M : Matrix (Fin (sizeAt p ℓ d)) (Fin (sizeAt p ℓ d)) ℤ,
      ∀ n : ℕ, nullity M ℓ (p^n) = if d < n then sizeAt p ℓ d else 0 := by
  exact sharp_field_proof ne d

/-- Section 2, exact depth of the torsion error for a mapping torus. -/
theorem sharp_torsion (p : ℕ) [Fact p.Prime] :
    let T := fun n => Nat.card (Away p (CellH (shift (slope p) p n)))
    ∃ x : ℤ_[p], Tendsto (fun n => (T n : ℤ_[p])) atTop (𝓝 x) ∧
      ∀ d, (p:ℤ_[p])^(d+1) ∣ (T d : ℤ_[p])-x ∧ ¬(p:ℤ_[p])^(d+2) ∣ (T d : ℤ_[p])-x := by
  exact tor_example p

section
variable {E A B R K : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [CommRing R] [Field K] [AddCommGroup A] [AddCommGroup B] {p : ℕ} [Fact p.Prime] {N H : ℕ → Subgroup E}

/-- Section 3, the transitive criterion for admissible actions. -/
theorem transitive_criterion (fg : DenseFG E) (ho : ∀ i, Open (H i)) :
    OrbitApprox p H ↔ TransitiveTest p H := by
  exact criterion_proof fg ho

/-- Section 3, a normal neighbourhood basis passes the tests. -/
theorem basis_tests (v : VirtualBasis p N) (fg : DenseFG E) :
    TransitiveTest p N := by
  exact v.tests fg

/-- Section 3, approximation for rational cohomology. -/
theorem transitive_rational [Module ℚ A] [Module ℚ B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E ℚ A B)
    (fin : ∀ i, FiniteDimensional ℚ (C.downstairs (N i))) :
    TestLimit p (fun H => finrank ℚ (C.downstairs H)) := by
  exact rat_test_proof v fg C fin

/-- Section 3, approximation for finite fields. -/
theorem transitive_finite [Finite K] [Module K A] [Module K B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E K A B)
    (fin : ∀ i, FiniteDimensional K (C.downstairs (N i)))
    (co : (Nat.card K).Coprime p) (unit : IsUnit (p:K)) :
    TestLimit p (fun H => finrank K (C.downstairs H)) := by
  exact finite_test_proof v fg C fin co unit

/-- Section 3, approximation for prime-to-p torsion. -/
theorem transitive_torsion [Module R A] [Module R B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E R A B)
    (fin : ∀ i, Finite (Away p (C.downstairs (N i)))) (unit : IsUnit (p:R)) :
    TestLimit p (fun H => Nat.card (Away p (C.downstairs H))) := by
  exact tor_test_proof v fg C fin unit

end

/-- Section 2, the second cellular Betti numbers of the cyclic covers and sharpness. -/
theorem sharp_bouquet {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) (d : ℕ) :
    ∃ M : Matrix (Fin (sizeAt p ℓ d)) (Fin (sizeAt p ℓ d)) ℤ,
      (∀ n : ℕ, bouquetBetti M ℓ (p^n) = if d < n then sizeAt p ℓ d else 0) ∧
      Tendsto (fun n => (bouquetBetti M ℓ (p^n) : ℤ_[p])) atTop (𝓝 (sizeAt p ℓ d : ℤ_[p])) ∧
      ∀ a : ℕ, (p:ℤ_[p])^a ∣ (bouquetBetti M ℓ (p^d):ℤ_[p]) - sizeAt p ℓ d ↔
        p^a ∣ sizeAt p ℓ d := by
  exact sharp_cycle_proof ne d

/-- Theorem 2, comparison with the two coefficient rings. -/
theorem compare_coefficients {p : ℕ} [Fact p.Prime] {H : Subgroup (G p)} (ho : Open H) :
    bettiQ p H = b p H ∧ torsionLocalized p H = T p H := by
  exact invariants_proof ho

/-- Theorem 2, cellular formulation with rational and localized coefficients, including the strengthened Farber condition. -/
theorem joint_limits (p : ℕ) [Fact p.Prime] :
    Residual p (GroupAt p) ∧ Function.Injective (embedding p (GroupAt p)) ∧
    (∀ N : ℕ → Subgroup (G p), Descending N → (∀ i, (N i).Normal) → Joint p N 0 1) ∧
    ∀ x y : ℤ_[p],
      ((∃ H : ℕ → Subgroup (G p), Descending H ∧ Joint p H x y) ↔ PrincipalUnit y) ∧
      (PrincipalUnit y → ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧ Joint p H x y ∧
        ∀ g : G p, g ≠ 1 → ∀ᶠ i in atTop, ∀ z, cosets (H i) g z ≠ z) := by
  exact joint_proof p

section
open Cells
variable {U Γ E I J K : Type} [Group U] [Group Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {p : ℕ} [Fact p.Prime] [Finite J] {D : ℕ → Subgroup U} {N : ℕ → Subgroup E}

/-- Theorem 1 on cellular complexes, rational coefficients. -/
theorem cellular_rational (φ : Γ →* E) (dense : DenseRange φ)
    (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (f : Filtration p D)
    (W : Window Γ ℚ I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank ℚ (W.cohomology (H.comap φ))) (fun d => p^d) := by
  exact dense_rat φ dense ι inj basis f W

/-- Theorem 1 on cellular complexes, prime field coefficients. -/
theorem cellular_prime (φ : Γ →* E) (dense : DenseRange φ)
    (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (f : Filtration p D)
    {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ p) (W : Window Γ (ZMod ℓ) I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank (ZMod ℓ) (W.cohomology (H.comap φ)))
      (fun d => orderOf (ℓ : ZMod (p^(d+1)))) := by
  exact dense_prime φ dense ι inj basis f ne W

/-- Theorem 1 on cellular complexes, torsion over ℤ[1/p]. -/
theorem cellular_torsion (φ : Γ →* E) (dense : DenseRange φ)
    (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (f : Filtration p D)
    (W : Window Γ (integerAway p) I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => Nat.card (Submodule.torsion (integerAway p) (W.cohomology (H.comap φ))))
      (fun d => p^(d+1)) := by
  exact dense_tor φ dense ι inj basis f W

/-- Section 3, cellular approximation over the rationals. -/
theorem criterion_rational (φ : Γ →* E) (dense : DenseRange φ) (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ ℚ I J K) :
    TestLimit p (fun H => finrank ℚ (W.cohomology (H.comap φ))) := by
  exact test_dense_rat φ dense v fg W

/-- Section 3, cellular approximation over finite fields. -/
theorem criterion_finite (φ : Γ →* E) (dense : DenseRange φ) {L : Type} [Field L] [Finite L]
    (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ L I J K)
    (co : (Nat.card L).Coprime p) (unit : IsUnit (p:L)) :
    TestLimit p (fun H => finrank L (W.cohomology (H.comap φ))) := by
  exact test_dense_fin φ dense v fg W co unit

/-- Section 3, cellular torsion over ℤ[1/p]. -/
theorem criterion_torsion (φ : Γ →* E) (dense : DenseRange φ) (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ (integerAway p) I J K) :
    TestLimit p (fun H => Nat.card (Submodule.torsion (integerAway p) (W.cohomology (H.comap φ)))) := by
  exact test_dense_tor φ dense v fg W

end

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Section 3, existence of the cofinal normal chain. -/
theorem virtual_basis (ve : Virtual p E) (fg : DenseFG E) :
    ∃ N : ℕ → Subgroup E, VirtualBasis p N := by
  exact virtual_basis_proof ve fg

/-- Section 3, every normal chain passes the tests. -/
theorem normal_criterion (ve : Virtual p E) (fg : DenseFG E) (T : ℕ → Subgroup E)
    (d : Descending T) (n : ∀ i, (T i).Normal) : TransitiveTest p T := by
  exact normal_test_proof ve fg T d n

/-- Section 3, summability for admissible actions and the exact convergence criterion. -/
theorem cardinality_criterion (ve : Virtual p E) (fg : DenseFG E) :
    (∀ (I : Type) (L : I → Subgroup E), Admissible L →
      Summable (fun i => ((L i).index : ℤ_[p]))) ∧
    ∀ H : ℕ → Subgroup E, (∀ i, Open (H i)) → (Converges p H ↔ TransitiveTest p H) := by
  exact cardinality_proof ve fg

end

/-- Section 2, the standard cyclic model and its quotients. -/
theorem cyclic_model (p : ℕ) [hp : Fact p.Prime] :
    Filtration p (cyclicLevels p) ∧ Descending (cyclicLevels p) ∧
    ∀ n : ℕ, Function.Surjective (reduction p n) ∧ (cyclicLevels p n).index = p^n := by
  exact cyclic_model_proof p

/-- Section 2, rank and torsion sharpness with the indicated coefficient rings. -/
theorem sharp_coefficients (p : ℕ) [Fact p.Prime] :
    let b := fun n => finrank ℚ (cellCoeff ℚ (torus p n))
    let T := fun n => Nat.card (Submodule.torsion (integerAway p)
      (cellCoeff (integerAway p) (shift (slope p) p n)))
    (Tendsto (fun n => (b n : ℤ_[p])) atTop (𝓝 0) ∧
      ∀ d, (p:ℤ_[p])^d ∣ (b d : ℤ_[p]) ∧ ¬(p:ℤ_[p])^(d+1) ∣ (b d : ℤ_[p])) ∧
    ∃ x : ℤ_[p], Tendsto (fun n => (T n : ℤ_[p])) atTop (𝓝 x) ∧
      ∀ d, (p:ℤ_[p])^(d+1) ∣ (T d : ℤ_[p])-x ∧ ¬(p:ℤ_[p])^(d+2) ∣ (T d : ℤ_[p])-x := by
  exact exact_sharp_proof p

/-- Section 4, successive cellular coboundaries compose to zero. -/
theorem cellular_chain {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) (v : Y → ℤ) :
    differential α (gradient α v) = 0 := by
  exact cellular_chain_proof α v

/-- Section 4, no nonzero universal two-cycle for the displayed differential. -/
theorem universal_boundary (p : ℕ) [Fact p.Prime] (c : ∀ _i : Roles p, GroupAt p →₀ ℤ)
    (cycle : ∀ i e, ∑ y ∈ (c i).support,
      c i y * differential (A:=magnitude p i) (universalSheet p i) e y = 0) : c = 0 := by
  exact boundary_proof p c cycle

/-- The uniform subgroup step of Theorem 1. No torsion-freeness is needed. -/
theorem power_subgroups (p : ℕ) [Fact p.Prime] {U E : Type} [Group U] [Group E]
    [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TopologicalSpace E]
    (ι : U →* E) (inj : Function.Injective ι) (op : IsOpenMap ι) (fg : DenseFG U)
    (pro : ∀ x : U, x ≠ 1 → ∃ N : Subgroup U, Open N ∧ Basic p N ∧ x ∉ N)
    (pow : ∀ x y : U, (y*x)⁻¹*(x*y) ∈ (Subgroup.closure
      (Set.range fun z : U => z^(if p = 2 then p*p else p))).topologicalClosure) :
    ∃ D : ℕ → Subgroup U, (∀ i x, x ∈ D i ↔ ∃ z, z^(p^i) = x) ∧
      Filtration p D ∧ Descending (fun i => (D i).map ι) := by
  obtain ⟨f,d⟩ := Power.full (p:=p) (G:=U) pro pow fg
  exact ⟨Power.P p,fun _ _ => Power.powers pro pow, f, Power.descend inj op d⟩

/-- For every subgroup and trivial coefficients over any commutative ring,
the degree-two cellular answer is ordinary group cohomology. -/
theorem bar_comparison (p : ℕ) [Fact p.Prime] (K : Subgroup (GroupAt p))
    (R : Type) [CommRing R] : Nonempty (Ordinary.H2 K R ≃ₗ[R]
      (∀ i : Roles p, cellCoeff R (A:=magnitude p i) (actionAt K i))) := by
  exact Ordinary.comparison K R

end NonNormalTower
