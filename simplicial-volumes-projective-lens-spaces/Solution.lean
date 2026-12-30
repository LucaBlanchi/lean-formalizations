module

public import Proofs

@[expose] public section
namespace CyclicBar

variable {m : ℕ}

/-- Exact mod-two minimum detected by the carry power in positive even degree for C₂. -/
theorem even_minimum (k : ℕ) : Minimum (2*(k+1)) (evenTest (m:=2) (k+1)) (2^(k+1)) := by
  exact even_min k

/-- Exact mod-two minimum detected by the carry power followed by the parity class for C₂. -/
theorem odd_minimum (k : ℕ) : Minimum (2*k+1) (oddTest (m:=2) k) (2^k) := by
  exact odd_min k

/-- The mod-two minimum in odd degree at least three, for all positive multiples of four. -/
theorem lens_minimum [NeZero m] (hm : 4 ∣ m) (k : ℕ) :
    Minimum (2*(k+1)+1) (oddTest (m:=m) (k+1)) (3*2^k) := by
  exact lens_min hm k

/-- Integer cycles with odd evaluation after reduction, using the sum of absolute coefficients. -/
theorem integral_minimum (k : ℕ) :
    (∃ z : Formal ℤ F, Degree z (2*k+1) ∧ Closed z ∧ detected (Int.castRingHom R) k z ∧
       intMass z = 2^k) ∧
    ∀ z : Formal ℤ F, Degree z (2*k+1) → Closed z → detected (Int.castRingHom R) k z →
      2^k ≤ intMass z := by
  exact std_integral k

/-- The same minimum for cycles with 2-adic integer coefficients and the 2-adic mass. -/
theorem two_adic_minimum (k : ℕ) :
    (∃ z : Formal ℤ_[2] F, Degree z (2*k+1) ∧ Closed z ∧ detected residue4 k z ∧
       mass z = 2^k) ∧
    ∀ z : Formal ℤ_[2] F, Degree z (2*k+1) → Closed z → detected residue4 k z →
      2^k ≤ mass z := by
  exact padic_projective k

/-- A strictly larger 2-adic lower bound for all positive multiples of eight. -/
theorem two_adic_lens_bound {m : ℕ} [NeZero m] (hm : 8 ∣ m) (k : ℕ) (z : Formal ℤ_[2] (ZMod m))
    (u : Degree z (2*(k+1)+1)) (h : Closed z) (v : detected residue4 (k+1) z) :
    2^(k+2) ≤ mass z := by
  exact padic_lens hm k z u h v

/-- Already at precision four the cost, counted in half-units, gives the stronger bound. -/
theorem precision_bound [NeZero m] (hm : 8 ∣ m) (k : ℕ) (z : Weighted (ZMod m))
    (u : Uniform4 z (2*(k+1)+1)) (h : Cycle4 z)
    (d : eval (reduction z) (oddTest (k+1)) = 1) :
    8*2^k ≤ cost z := by
  exact cost_bound hm k z u h d

/-- Up to order, any three detected mod-two words have the half-turn pattern. -/
theorem three_word_classification [NeZero m] (hm : 8 ∣ m) (a b c u v w r s t : ZMod m)
    (hz : Cycle [[a,b,c],[u,v,w],[r,s,t]])
    (e : eval [[a,b,c],[u,v,w],[r,s,t]] (oddTest 1) = 1) :
    Matches a b c u v w r s t ∨ Matches a b c r s t u v w ∨ Matches u v w r s t a b c := by
  exact classify hm (mkValid (by omega) hz e)


open Geo

/-- All odd-dimensional lens spaces here have free rank-one top singular homology. -/
theorem lens_orientation (A : Type) [CommRing A] (r : ℕ) [NeZero r] (k : ℕ) :
    ∃ z : Sc A (Geo.Odd r k) (2*k+2), Basis Set.univ z := by
  exact ⟨_,odd_basis r k⟩

/-- The projective space formulas, using the number of nonzero singular coefficients. -/
theorem projective_weightless (k : ℕ) :
    Weightless F (EvenRP (k+1)) (2*(k+1)) (2^(k+1)) ∧
    Weightless F (Geo.Odd 2 k) (2*k+1) (2^k) := by
  exact ⟨projective_even k,(projective_odd k).1⟩

/-- Integral and 2-adic integral simplicial volumes of real projective space. -/
theorem projective_volumes (k : ℕ) :
    LeastBasis (fun z : Sc ℤ (Geo.Odd 2 k) (2*k+2) => size z) (2^k) ∧
    LeastBasis (fun z : Sc ℤ_[2] (Geo.Odd 2 k) (2*k+2) => size z) (2^k) := by
  exact ⟨integral_projective k,adic_projective k⟩

/-- Exact singular weightless volume when the lens-space order is divisible by four. -/
theorem lens_weightless (r : ℕ) [NeZero r] (hm : 4 ∣ r) (k : ℕ) :
    Weightless F (Geo.Odd r (k+1)) (2*(k+1)+1) (3*2^k) := by
  exact (lens_odd hm k).1

/-- Every singular generator over the 2-adic integers has the stronger lower bound. -/
theorem lens_integral_adic (r : ℕ) [NeZero r] (hm : 8 ∣ r) (k : ℕ)
    (z : Sc ℤ_[2] (Geo.Odd r (k+1)) (2*(k+1)+2)) (e : Basis Set.univ z) :
    2^(k+2) ≤ size z := by
  exact adic_lens hm k z e

/-- Every integral orientation has a minimal rational 2-adic representative of the stated size. -/
theorem lens_rational_adic {r : ℕ} [NeZero r] {a k : ℕ}
    (hm : r = 2^(a+1)) (l : a+1 ≤ k) :
    RationalVolume 2 (Geo.Odd r k) (2*k+1) (2^(a+1)) := by
  exact rational_binary hm l

/-- Theorem 1, both strict comparisons on the same closed lens space. -/
theorem lens_separation {r : ℕ} [NeZero r] {a k : ℕ}
    (hm : r = 2^a) (ha : 3 ≤ a) (l : a ≤ k+1) :
    RationalVolume 2 (Geo.Odd r (k+1)) (2*(k+1)+1) (2^a) ∧
    Weightless F (Geo.Odd r (k+1)) (2*(k+1)+1) (3*2^k) ∧
    ((2:ℝ)^a < 3*2^k ∧ 3*2^k < (2:ℝ)^(k+2)) ∧
    (∀ z : Sc ℤ_[2] (Geo.Odd r (k+1)) (2*(k+1)+2), Basis Set.univ z → 2^(k+2) ≤ size z) := by
  have d : 8 ∣ r := hm.symm ▸ pow_dvd_pow 2 ha
  refine ⟨?_,lens_weightless r (dvd_trans (by decide : 4 ∣ 8) d) k,binary_strict l,
    lens_integral_adic r d k⟩
  cases a with
  | zero => omega
  | succ a => exact lens_rational_adic hm l

/-- Both rational p-adic bounds for every prime dividing the order, in either orientation. -/
theorem lens_field_bounds {p r a k : ℕ} [Fact p.Prime] [NeZero r]
    (hm : p^(a+1) ∣ r) (ht : ¬ p^(a+2) ∣ r)
    {z : Sc ℤ (Geo.Odd r k) (2*k+2)} (g : Basis Set.univ z) :
    (∃ c, Rep (coeff (Int.castRingHom ℚ_[p]) z) c ∧ size c ≤ (p:ℝ)^(a+1)) ∧
    ∀ c, Rep (coeff (Int.castRingHom ℚ_[p]) z) c → min (2^k) ((p:ℝ)^(a+1)) ≤ size c := by
  exact field_bounds hm ht g

/-- Dimension comparison for both coefficient choices and arbitrary covering order. -/
theorem lens_slicing {p r b : ℕ} [Fact p.Prime] [NeZero r] (hb : 0 < b) (d : p ∣ r) (k : ℕ) :
    2^k * sv (ZMod (p^b)) r 1 ≤ sv (ZMod (p^b)) r (k+1) ∧
    2^k * nv ℤ_[p] r 1 ≤ nv ℤ_[p] r (k+1) := by
  exact ⟨sv_slice (finite p hb) d k,nv_slice d k⟩

/-- A support obstruction for all fundamental cycles in dimension three. -/
theorem lens_torsion {p a b : ℕ} [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    (∀ c : Sc (ZMod (p^b)) (Geo.Odd (p^a) 1) 4, Basis Set.univ c →
      p^(min a b) ≤ 2^(c.support.card+1)) ∧
    ∀ c : Sc ℤ_[p] (Geo.Odd (p^a) 1) 4, Basis Set.univ c → p^a ≤ 2^(c.support.card+1) := by
  have e := dvd_pow_self p ha.ne'
  constructor
  · intro c h
    exact (torsion_sv (pow_dvd_pow p (min_le_left a b))
      (ZMod.castHom (pow_dvd_pow p (min_le_right a b)) _) (finite p hb) e).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (sv_le h) _))
  intro c h
  exact (torsion_sv (dvd_refl _) (PadicInt.toZModPow a) (padic p) e).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (sv_le h) _))

/-- The two-precision norm bound, without a prime-power restriction on the lens order. -/
theorem lens_reductions (p b r k : ℕ) [Fact p.Prime] [NeZero r] :
    let a := ((p:ℝ)^b)⁻¹
    (sv (ZMod p) r k : ℝ) + a * ((sv (ZMod (p^(b+1))) r k : ℝ) - sv (ZMod p) r k) ≤
      nv ℤ_[p] r k := by
  exact reduction_volume p b r k

/-- The divided shuffle bounds, with the binary addition-chain estimate. -/
theorem lens_shuffle (p a b k : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    (sv (ZMod (p^b)) (p^a) k : ℝ) ≤
      pairings (k+1) * (1 + 2 * Real.logb 2 p * min a b) ^ k ∧
    nv ℤ_[p] (p^a) k ≤ pairings (k+1) *
      (1 + 2 * Real.logb 2 p * ∑ i ∈ Finset.range a, (p:ℝ)⁻¹ ^ i) ^ k := by
  exact ⟨sv_explicit p a b k ha hb,nv_explicit p a k ha⟩

/-- Theorem 2 with one explicit dimension constant for the two upper bounds. -/
theorem lens_growth (p a b k : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    let D := min a b * Real.logb 2 p
    (2^k * max 2 (D-1) ≤ (sv (ZMod (p^b)) (p^a) (k+1) : ℝ) ∧
      (sv (ZMod (p^b)) (p^a) (k+1) : ℝ) ≤ Geo.constant (k+1)*D^(k+1)) ∧
    (2^k * max 2 (Real.logb 2 p - 1) ≤ nv ℤ_[p] (p^a) (k+1) ∧
      nv ℤ_[p] (p^a) (k+1) ≤ Geo.constant (k+1)*Real.logb 2 p^(k+1)) := by
  exact ⟨sv_growth p a b k ha hb,nv_growth p a k ha⟩

/-- The absolute comparisons in dimension three, with constants 1/2 and 15. -/
theorem lens_dimension_three (p a b : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    let D := min a b * Real.logb 2 p
    D / 2 ≤ (sv (ZMod (p^b)) (p^a) 1 : ℝ) ∧
    (sv (ZMod (p^b)) (p^a) 1 : ℝ) ≤ 15*D ∧
    Real.logb 2 p / 2 ≤ nv ℤ_[p] (p^a) 1 ∧ nv ℤ_[p] (p^a) 1 ≤ 15 * Real.logb 2 p := by
  exact three_growth p a b ha hb

/-- Theorem 2, the positive gap persists for every sufficiently large exponent. -/
theorem lens_eventual_gap (p k : ℕ) [Fact p.Prime] :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      (sv (ZMod p) (p^a) (k+1) : ℝ) + η ≤ nv ℤ_[p] (p^a) (k+1) := by
  exact strict_gap p k

/-- The cost scale computes exactly the minimum p-adic absolute value among lifts. -/
theorem lens_quotient_norm (p b : ℕ) [Fact p.Prime] (hb : 0 < b) (x : ZMod (p^b)) :
    IsLeast {q : ℝ | ∃ y : ℤ_[p], PadicInt.toZModPow b y = x ∧ ‖y‖ = q}
      ((price p b x : ℝ) / (p:ℝ)^(b-1)) := by
  exact minimum_lift hb x

/-- Proposition 7, eventual stabilization for both norms. -/
theorem lens_stabilization (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) :
    ∃ t : ℕ, ∃ q : ℝ, ∃ n : ℕ, ∀ a ≥ n,
      sv (ZMod (p^b)) (p^a) k = t ∧ quotientVolume p b (p^a) k = q := by
  exact both_stable p k hb

/-- Proposition 7, arbitrarily many levels separated simultaneously for both norms. -/
theorem lens_precisions (p k : ℕ) [Fact p.Prime] :
    ∃ f : ℕ → ℕ, f 0 = 1 ∧ StrictMono f ∧ ∀ n a : ℕ, f n ≤ a →
      StrictMonoOn (fun i => sv (ZMod (p^(f i))) (p^a) (k+1)) (Set.Iic n) ∧
      StrictMonoOn (fun i => quotientVolume p (f i) (p^a) (k+1)) (Set.Iic n) := by
  exact levels p k

/-- The two closed hemispheres carry product charts with transition z ↦ z^r. -/
theorem disc_clutching (r : ℕ) [NeZero r] : Clutched r := by
  exact clutched r

/-- Relative generators exist and are detected exactly on the boundary. -/
theorem disc_orientation (A : Type) [CommRing A] (r : ℕ) [NeZero r] :
    (∃ z : Sc A (Disc r) 5, RelativeBasis z) ∧
    ∀ z : Sc A (Disc r) 5, RelativeBasis z ↔ DiscBasis z := by
  exact ⟨(DiscBasis.exists A r).imp (fun _ => DiscBasis.iff.mp),fun _ => DiscBasis.iff.symm⟩

/-- The weightless mod-p upper bound is uniform over all positive multiples of p. -/
theorem disc_uniform_support (p : ℕ) [Fact p.Prime] :
    ∃ t : ℕ, ∀ r : ℕ, ∀ [NeZero r], p ∣ r → discSupport (ZMod p) r ≤ t := by
  exact disc_uniform p

/-- Theorem 9 for the disc bundle of Euler number p^a. -/
theorem disc_eventual_gap (p : ℕ) [Fact p.Prime] :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ a ≥ N,
      (discSupport (ZMod p) (p^a) : ℝ) + η ≤ discMass ℤ_[p] (p^a) := by
  exact disc_gap p

/-- Product bounds on arbitrary generators and a shuffle construction realizing the upper bound. -/
theorem lens_products (A : Type) [CommRing A] (r k s j : ℕ) [NeZero r] [NeZero s]
    (u : 1 < r) (v : 1 < s) :
    ClosedPair r k s j ∧
    (∀ z : Sc A (PairLens r k s j) (pairDim k j+1), Basis Set.univ z →
      sv A r k ≤ z.support.card ∧ sv A s j ≤ z.support.card) ∧
    (∃ z : Sc A (PairLens r k s j) (pairDim k j+1), Basis Set.univ z ∧
      z.support.card ≤ sv A r k * sv A s j * (pairDim k j).choose (2*j+1)) := by
  exact ⟨closed_pair r k s j,fun _ => pair_lowers u v,pair_uppers u v k j⟩

/-- Corollary 8, both strict comparisons on the same closed connected oriented manifold. -/
theorem lens_product_separation (p : ℕ) [Fact p.Prime] :
    ∃ k a : ℕ, 0 < k ∧ 0 < a ∧ ClosedPair p k (p^a) 1 ∧ PairGap p k a := by
  exact (example_pair p).imp (fun k t => t.imp (fun a h => ⟨h.1,h.2.1,closed_pair p k (p^a) 1,h.2.2⟩))

/-- Binary addition-chain estimates with a single word for the zero pair. -/
theorem lens_three_binary (p : ℕ) [Fact p.Prime] :
    ∃ l : ℕ, 2+3*(l:ℝ) < 6*Real.logb 2 p ∧ ∀ a b : ℕ, 0 < a → 0 < b →
      (sv (ZMod (p^b)) (p^a) 1 : ℝ) ≤ 1 + 3*l*(min a b : ℕ) ∧
      nv ℤ_[p] (p^a) 1 ≤ 1 + 3*l*∑ i ∈ Finset.range a, (p:ℝ)⁻¹ ^ i := by
  exact three_binary p

/-- Precision six suffices in dimension three at every prime. -/
theorem lens_precision_six (p a : ℕ) [Fact p.Prime] (ha : 6 ≤ a) :
    sv (ZMod p) (p^a) 1 < sv (ZMod (p^6)) (p^a) 1 ∧
    (sv (ZMod p) (p^a) 1 : ℝ) + ((p:ℝ)^5)⁻¹ ≤ nv ℤ_[p] (p^a) 1 := by
  exact precision_six p a ha

end CyclicBar
