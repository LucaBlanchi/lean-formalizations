module

public import Proofs

@[expose] public section
open Matrix Convexity
namespace BoundaryMinors

/-- An elementary incidence matrix has determinant of absolute value at most one. -/
theorem unit_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i, Atom (M i)) :
    |M.det| ≤ 1 := by
  exact unimodular M h

/-- Improved determinant bound on every admissible collapsed minor. -/
theorem minor_bound {F I : Type*} [Fintype F] [DecidableEq F] {n P J : ℕ}
    (hn : 0 < n) (l : J ≤ P)
    (B : Matrix I F ℤ) (h : Boundary P J B)
    (s : Fin n → I) (c : F → Option (Fin n)) (g : Good J c) :
    |(minor B s c).det| ≤ (P : ℤ)^n - (J : ℤ)^n := by
  exact compressed_bound hn l B h s c g

/-- Divisibility at sufficient precision gives an integral cycle agreeing modulo p. -/
theorem lift_mod_prime {F I : Type*} [DecidableEq F] {p P J k : ℕ}
    [Fintype I] (hp : p.Prime) (l : J < P) (h : 2 ≤ P)
    (B : Matrix I F ℤ) (e : Boundary P J B)
    (large : D P J (Fintype.card I) < (p:ℤ)^k)
    (x : I → ℤ) (hx : ∀ i, (p:ℤ)^k ∣ (x ᵥ* B) i) :
    ∃ y : I → ℤ, y ᵥ* B = 0 ∧ ∀ i, (p:ℤ) ∣ y i - x i := by
  exact lift_any hp l h B e large x hx

/-- The face-count assumptions hold for arbitrary alternating boundaries. -/
theorem alternating_structure {F X : Type*} [DecidableEq F] (n : ℕ) (f : X → ℕ → F) :
    Boundary (slots n) (pairs n) (alternating n f) := by
  exact alternating_bound n f

/-- The two prime thresholds on all continuous singular simplices with a specified degree test. -/
theorem singular_thresholds {X : Type*} [TopologicalSpace X] {n p V N : ℕ} [Fact p.Prime]
    (dim : 2 ≤ n+1) (w : Simplex X (n+1) → ℤ)
    (e : Least (boundary X n) w (ZMod p) N) (v : Least (boundary X n) w ℚ V) :
    (threshold (n+1) (V-1) < (p:ℤ) →
      V ≤ N ∧ Lower (boundary X n) w ℤ_[p] (V:ℝ) ∧ Lower (boundary X n) w ℚ_[p] (V:ℝ)) ∧
    (threshold (n+1) N < (p:ℤ) →
      V ≤ N ∧ Optimum (boundary X n) w ℤ_[p] (N:ℝ) ∧ Optimum (boundary X n) w ℚ_[p] (N:ℝ)) := by
  exact comparison dim w e v

/-- At arbitrary primes, either the modular size lifts or both costs have the stated gap under the indicated hypotheses. -/
theorem singular_gap {X : Type*} [TopologicalSpace X] {n p N k : ℕ} [Fact p.Prime]
    (dim : 2 ≤ n+1) (w : Simplex X (n+1) → ℤ)
    (e : Least (boundary X n) w (ZMod p) N) (t : threshold (n+1) N < (p:ℤ)^(k+1)) :
    (∃ (I : Type) (_inst : Fintype I) (s : I → Simplex X (n+1)) (x : I → ℤ_[p]),
      Fintype.card I = N ∧ Fundamental (boundary X n) w s x) ∨
    (Lower (boundary X n) w ℤ_[p] (N+(p:ℝ)^(-(k:ℤ))) ∧
      (N+(p:ℝ)^(-(k:ℤ)) ≤ p → Lower (boundary X n) w ℚ_[p] (N+(p:ℝ)^(-(k:ℤ))))) := by
  exact gap_singular dim w e t


universe u v

open CapVolume CapVolume.Spectrum Finset
open scoped Simplicial Classical

/-- Lemma 5.1 for simplicial pairs, allowing modules of infinite length. -/
theorem cap_length {X : SSet.{u}} {m : ℕ} {R : Type v} [CommRing R]
    (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, Module.length R (capImage A α d) ≤
      ∑ j : c.support, Module.length R (R ∙ c j) := by
  exact length_bound A α c hc hα ε

/-- Every rectangular p-adic matrix admits a diagonal presentation.
Its sum of norms is independent of all choices. -/
theorem spectral_mass {p : ℕ} [Fact p.Prime] {I J : Type*} [Fintype I] [Fintype J]
    (D : Matrix I J ℚ_[p]) : ∃! r, Mass D r := by
  exact exists_mass D

section
variable {X : SSet.{u}} {m p : ℕ} [Fact p.Prime] {A : X.Subcomplex}
  {B : Type*} [Fintype B] {U V : B → Type*} [∀ b, Fintype (U b)] [∀ b, Fintype (V b)]

/-- Proposition 5.2, rectangular cup matrices and relative p-adic classes. -/
theorem spectral_lower (α : homology ℚ_[p] A m)
    (d : B → ℕ) (u : Function.Injective d) (v : ∀ i, d i ≤ m) (w : ∀ i j, d i % 2 = d j % 2)
    (a : ∀ i, U i → Test p X (d i)) (b : ∀ i, V i → RelTest p A (m-d i))
    (r : B → ℝ) (h : ∀ i, Mass (cupMatrix α (a i) (b i)) (r i)) :
    ∑ i, r i ≤ classVolume A α := by
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => (exists_mass _).unique (h i) (net_spec _))) (block_mass α d u v w a b)

/-- Proposition 5.2, determinant form for square nonsingular blocks. -/
theorem determinant_lower [∀ i, DecidableEq (U i)] (α : homology ℚ_[p] A m)
    (d : B → ℕ) (u : Function.Injective d) (v : ∀ i, d i ≤ m) (w : ∀ i j, d i % 2 = d j % 2)
    (a : ∀ i, U i → Test p X (d i)) (b : ∀ i, U i → RelTest p A (m-d i))
    (h : ∀ i, (cupMatrix α (a i) (b i)).det ≠ 0)
    (n : ℕ) (hn : 0 < n) (hn' : n = ∑ i, Fintype.card (U i)) :
    n * (∏ i, ‖(cupMatrix α (a i) (b i)).det‖) ^ (n:ℝ)⁻¹ ≤ classVolume A α := by
  exact det_bound α d u v w a b h n hn hn'

end

open CapVolume.Profile

section
variable {X : SSet.{u}} {m p h : ℕ} [Fact p.Prime] {A : X.Subcomplex}
    {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}
    {c : Chains ℚ_[p] X m} {a : c.support → ℤ}

/-- The finite-precision torsion profile follows from integral split summands and cap injectivity. -/
theorem torsion_profile (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (w : Represents A z c) (q : Costs p c a) (g : ∀ i, a i ≤ h) :
    ProfileIneq a (freeCount B m ε) (exponents r t m ε) h := by
  exact profile u v ε w q g

/-- All finitely supported p-adic chains admit the required integral exponents. -/
theorem coefficient_exponents (c : Chains ℚ_[p] X m) :
    ∃ (a : c.support → ℤ) (h : ℕ), Costs p c a ∧ Highest a h := by
  exact cost_exists c

/-- Theorem 5.3 with explicit Poincaré–Lefschetz and integral cohomology hypotheses. -/
theorem denominator_bounds (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (w : Represents A z c) (e : Reduced A c) (q : Costs p c a) (g : Highest a h) :
    Three p (freeCount B m ε) (multiplicity A m) h (exponents r t m ε) (relMass A c) := by
  exact torsion_bound u v ε w e q g

/-- Comparison with the integral p-adic volume following Theorem 5.3. -/
theorem volume_interval (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ) :
    min (basedMass A z) ((freeCount B m ε:ℝ) + multiplicity A m * ((p:ℝ)-2+(p:ℝ)⁻¹)) ≤
      basedMass A (change (embed p) z) ∧ basedMass A (change (embed p) z) ≤ basedMass A z := by
  exact interval u v ε

/-- Corollary 5.4, the lower estimate from sufficiently deep cyclic summands. -/
theorem deep_torsion (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (g : ∀ i, 0 < exponents r t m ε i ∧
      freeCount B m ε + Fintype.card (Factors r m ε) ≤ p^(exponents r t m ε i)) :
    (freeCount B m ε:ℝ) + Fintype.card (Factors r m ε) ≤ basedMass A (change (embed p) z) := by
  exact deep_lower u v ε g

end

section
variable {X : SSet.{u}} {m p : ℕ} [Fact p.Prime] {A : X.Subcomplex}
    {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}

/-- Integral data determine each residual Betti number. -/
theorem residual_betti (v : Complete p X m B r t) (d : ℕ) (g : d ≤ m) :
    Module.finrank (ZMod p) (Cohomology (ZMod p) X d) = B d + r d + r (d+1) := by
  exact residue_dim (v d (by omega)) (v (d+1) (by omega))

/-- Corollary 5.4 with the exact residual Betti sum and the deep-torsion criterion. -/
theorem residual_volume (u : Oriented A z) (v : Complete p X m B r t) (a : r 0 = 0)
    (b : r (m+1) = 0) (g : ∀ d ≤ m, ∀ i, largest B m + torsionCount r m ≤ p^(t d i)) :
    max (fieldSum p X m 0) (fieldSum p X m 1) = largest B m + torsionCount r m ∧
    (↑(max (fieldSum p X m 0) (fieldSum p X m 1)):ℝ) ≤ basedMass A (change (embed p) z) := by
  exact ⟨exact_max v a b,deep_max u v a b g⟩

end

section
open CapVolume.Front CapVolume.Profile
variable {X : SSet.{u}} {m d : ℕ} {A : X.Subcomplex} {z : Chains ℤ X m}

/-- Proposition 4.1. The cardinality bound needs only integral detection. -/
theorem torsion_order (hz : RelativeCycle A z) (u : Detects A z) (p : d+1 ≤ m) :
    Finite (Tor X (d+1)) ∧ Nat.card (Tor X (d+1)) ≤ slots (d+1)^z.support.card := by
  exact Front.power hz u p

/-- Proposition 4.1. The Betti sum and the logarithmic torsion term use the same support. -/
theorem torsion_support (hz : RelativeCycle A z) (u : Detects A z) (v : Detects A (rational z))
    (p : d+1 ≤ m) (a : 1 < slots (d+1)) :
    (suffix X m (d+1) : ℝ) + Real.logb (slots (d+1)) (Nat.card (Tor X (d+1))) ≤
      z.support.card := by
  exact Front.logarithm hz u v p a

end


section
open CapVolume.Degree CapVolume.Profile
variable {X : SSet.{u}} {m p k : ℕ} [Fact p.Prime] {z : Chains ℤ X (m+1)}

/-- Proposition 6.1 for fundamental classes with the orientation given only over the integers. -/
theorem class_thresholds (dim : 2 ≤ m+1) (g : Generator z) :
    let V := supportVolume ℚ z
    let N := supportVolume (ZMod p) z
    (threshold (m+1) (V-1) < (p:ℤ) →
      V ≤ N ∧ (V:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧ (V:ℝ) ≤ basedMass ⊥ (castTo ℚ_[p] z)) ∧
    (threshold (m+1) N < (p:ℤ) →
      V ≤ N ∧ basedMass ⊥ (castTo ℤ_[p] z) = (N:ℝ) ∧ basedMass ⊥ (castTo ℚ_[p] z) = (N:ℝ) ∧
      (∃ c : Chains ℤ_[p] X (m+1), Represents z c ∧ relMass ⊥ c = N) ∧
      (∃ c : Chains ℚ_[p] X (m+1), Represents z c ∧ relMass ⊥ c = N)) := by
  exact Degree.compare_classes dim g

/-- The precision gap in the same homology classes. -/
theorem class_gap (dim : 2 ≤ m+1) (g : Generator z)
    (t : threshold (m+1) (supportVolume (ZMod p) z) < (p:ℤ)^(k+1)) :
    let N := supportVolume (ZMod p) z
    let a := (N:ℝ)+(p:ℝ)^(-(k:ℤ))
    (∃ c : Chains ℤ_[p] X (m+1), Represents z c ∧ c.support.card = N) ∨
    (a ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
      (a ≤ p → a ≤ basedMass ⊥ (castTo ℚ_[p] z))) := by
  exact Degree.gap_classes dim g t

/-- The extra integral hypothesis needed for a two-way degree test modulo p. -/
theorem top_generators (g : Generator z) (u : Unramified p X m) :
    Generates (castTo (ZMod p) z) ∧ Generates (castTo ℚ z) ∧
    Generates (castTo ℤ_[p] z) ∧ Generates (castTo ℚ_[p] z) := by
  exact ⟨Degree.residual g u,Degree.flat g,Degree.flat g,Degree.flat g⟩

/-- Rational minimal support can be realized by an integral multiple of nonzero degree. -/
theorem nonzero_degree (g : Generator z) :
    ∃ (y : Chains ℤ X (m+1)) (a : ℤ),
      a ≠ 0 ∧ Multiple z y a ∧ y.support.card = supportVolume ℚ z := by
  exact Degree.optimal_multiple g

/-- Only primes up to the rational threshold and divisors of one degree need checking. -/
theorem large_prime_agreement (dim : 2 ≤ m+1) (g : Generator z)
    {y : Chains ℤ X (m+1)} {a : ℤ} (h : Multiple z y a)
    (s : y.support.card = supportVolume ℚ z) (u : ¬(p:ℤ) ∣ a)
    (v : threshold (m+1) (supportVolume ℚ z - 1) < (p:ℤ)) : Agreement p z := by
  exact Degree.good_prime dim g h s u v

/-- The four volumes agree at all sufficiently large primes. -/
theorem eventual_agreement (dim : 2 ≤ m+1) (g : Generator z) :
    ∃ b : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], b < p → Agreement p z := by
  exact Degree.eventually_agree dim g

end


section
open CapVolume.Degree CapVolume.Profile
variable {X : SSet.{u}} {m p k : ℕ} [Fact p.Prime] {z : Chains ℤ X (m+1)}

/-- Section 7. A degree-one class costs at least the parity floor. -/
theorem parity_floor (g : Generator z) :
    minimumTerms (m+1) ≤ supportVolume ℚ z ∧
    minimumTerms (m+1) ≤ supportVolume (ZMod p) z ∧
    (supportVolume (ZMod p) z:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
    (↑(min (supportVolume (ZMod p) z) p):ℝ) ≤ basedMass ⊥ (castTo ℚ_[p] z) := by
  rw [←Degree.terms X]
  exact ⟨Degree.lower_count g,Degree.lower_count g,Degree.lower_integral g,Degree.lower_field g⟩

/-- Appendix. The obstruction modulo p² and the two-term cycle force cost p+1. -/
theorem two_term_volume {a : ℤ} {i j : X _⦋m+1⦌} (g : Generator z)
    (v : Precision p z) (u : NoSingle p z) (h : p+1 ≤ supportVolume (ZMod p) z)
    (d : Multiple z (twoTerm p i j) ((p:ℤ)*a)) (e : ¬(p:ℤ) ∣ a) :
    basedMass ⊥ (castTo ℚ_[p] z) = (p:ℝ)+1 := by
  exact Degree.two_term g v u h d e

/-- Section 7. All volume conclusions from the geometric and cohomological input cycles. -/
theorem prescribed_volumes (g : Generator z) (S : Finset ℕ) (k : ℕ → ℕ) (R : ℕ → ℝ)
    (u : Away z S) (v : ∀ p ∈ S, LocalData z p (k p) (R p)) :
    supportVolume ℚ z = minimumTerms (m+1) ∧
    ∀ p : ℕ, ∀ [Fact p.Prime],
      (p ∈ S →
        basedMass ⊥ (castTo ℚ_[p] z) = prescribedCost (m+1) p (k p) ∧
        (supportVolume (ZMod p) z:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
        R p * prescribedCost (m+1) p (k p) ≤ (supportVolume (ZMod p) z:ℝ)) ∧
      (p ∉ S → Agreement p z) := by
  exact Degree.all_primes g S k R u v

end


section
open CapVolume.Stable CapVolume.Profile
variable {ι I : Type*} [Fintype I] {m p : ℕ} [Fact p.Prime] {a : ℤ} {b C : ℝ}
  {F : Family ι m} {P : (I → ℕ) → ι} {D : I → ℕ}

/-- Section 3. A fixed nonzero degree and bounded integral costs imply vanishing. -/
theorem stable_vanishing (v : F.Unbounded) (u : a ≠ 0) (t : F.Fixed a C) :
    F.weight ℚ = 0 ∧ F.volume ℚ_[p] = 0 ∧
    (¬(p:ℤ) ∣ a → F.weight (ZMod p) = 0 ∧ F.volume ℤ_[p] = 0) := by
  exact Stable.tower_zero v u t

/-- Section 3. Linear rank growth gives both lower bounds at a retained prime. -/
theorem stable_lower [Nonempty ι] (g : F.Rank p b) :
    b ≤ F.weight (ZMod p) ∧ F.weight (ZMod p) ≤ F.volume ℤ_[p] := by
  exact Stable.tower_lower g

/-- Proposition 3.2 from mod-p product ranks and cycles of omitted degrees. -/
theorem product_growth (v : ProductRank F P D) (c : 0 ≤ C) (u : ProductCycles F P D C) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : I → ℕ, ∃ p : Nat.Primes,
      (∀ q : Nat.Primes, growth D d q ≤ growth D d p) ∧
      (growth D d p:ℝ) ≤ basedMass ⊥ (F.cycle (P d)) ∧
      basedMass ⊥ (F.cycle (P d)) ≤ K * growth D d p := by
  exact Stable.order_growth v c u

/-- Section 3. Under transfer, a common prime is necessary and sufficient. -/
theorem stable_product (g : ProductDegrees F P) (v : ProductRank F P D)
    (c : 0 ≤ C) (u : ProductCycles F P D C) (t : Transfer F P) :
    0 < F.volume ℤ ↔ Common D := by
  exact Stable.stability g v c u t

end


section
open CapVolume.Stable CapVolume.Profile CapVolume.External CapVolume.Degree
variable {ι I : Type*} [Fintype I] {m : ℕ} {F : Family.{u} ι m}
  {P : (I → ℕ) → ι} {D : I → ℕ}

/-- Proposition 3.2 and the stable criterion for actual products assembled from the individual factors. -/
theorem assembled_products (g : Structured F P D) :
    (∃ K : ℝ, 0 < K ∧ ∀ d : I → ℕ, ∃ p : Nat.Primes,
      (∀ q : Nat.Primes, growth D d q ≤ growth D d p) ∧
      (growth D d p:ℝ) ≤ basedMass ⊥ (F.cycle (P d)) ∧
      basedMass ⊥ (F.cycle (P d)) ≤ K * growth D d p) ∧
    (ProductDegrees F P → Refinement F P → (0 < F.volume ℤ ↔ Common D)) := by
  obtain ⟨v,C,c,h⟩ := External.build_product g
  exact ⟨Stable.order_growth v c h,fun d t => Stable.stability d v c h (External.transfer_bound t)⟩

/-- The arithmetic of a tower from fixed-degree maps and linear growth of homology ranks. -/
theorem stable_sources {a : ℤ} (S : Finset ℕ) (R : ℕ → ℝ)
    (v : F.Unbounded) (u : a ≠ 0) (t : FixedSource F.cycle a)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → ¬(p:ℤ) ∣ a)
    (g : ∀ p : ℕ, ∀ [Fact p.Prime], p ∈ S → ∀ i,
      Detects ⊥ (castTo (ZMod p) (F.cycle i)) ∧
      ∃ d ≤ m+1, R p * F.degree i ≤ Module.finrank (ZMod p)
        (homology (ZMod p) (⊥ : (F.space i).Subcomplex) d)) :
    ∀ p : ℕ, ∀ [Fact p.Prime],
      F.weight ℚ = 0 ∧ F.volume ℚ_[p] = 0 ∧
      (p ∉ S → F.weight (ZMod p) = 0 ∧ F.volume ℤ_[p] = 0) ∧
      (p ∈ S → R p ≤ F.weight (ZMod p) ∧ F.weight (ZMod p) ≤ F.volume ℤ_[p]) := by
  exact External.sources S R v u t h g

end

section
open CategoryTheory CapVolume.External CapVolume.Degree CapVolume.Stable
variable {m k : ℕ} {U V : TopCat.{u}} {f : U ⟶ V}

/-- Transfer of integral representatives along a finite topological covering. -/
theorem cover_transfer (h : IsCoveringMap f) (l : 0 < k)
    (v : ∀ b : V, Nat.card {u : U // f u = b} = k)
    {y : Chains ℤ (singular V) m} {z : Chains ℤ (singular U) m}
    (g : Generator z) (u : Generator y)
    (a : Multiple y (project (TopCat.toSSet.map f) z) (k:ℤ))
    {x : Chains ℤ (singular V) m} (t : Degree.Represents y x) :
    ∃ c, Degree.Represents z c ∧ mass c ≤ (k:ℝ) * mass x ∧
      project (TopCat.toSSet.map f) c = (k:ℤ) • x := by
  exact External.cover_transfer h l v g u a t

end

end BoundaryMinors
