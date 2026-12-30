module

public import Proofs

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K] {m : ℕ}

/-- The cap formula induces a linear map on absolute cohomology with values
in relative homology. It has the stated image for every representative. -/
theorem cap_descends (A : X.Subcomplex) (α : homology R A m) (d : ℕ) (hd : d ≤ m) :
    ∃ f : Cohomology R X d →ₗ[R] homology R A (m-d),
      (∀ c : Chains R X m, (relations R A m).mkQ c = α.val →
        ∀ a : cocycles R X d, (f ((coboundaries R X d).mkQ a)).val = cap A c d a) ∧
      f.range.map (homology R A (m-d)).subtype = capImage A α d :=
  descends A α d hd

/-- Lemma 2.1, filtration and epimorphisms. The finite set s indexes any
earlier degrees of the same parity. For the standard filtration take all
such degrees below e. -/
theorem ring_filtration (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    layers c ∅ = ⊥ ∧ layers c s ≤ layers c (insert e s) ∧
      layers c (insert e s) ≤ weighted c ∧
      ∃ f : GradedPiece c s e →ₗ[R] capImage A α e, Function.Surjective f :=
  ⟨by simp [layers], Finset.sup_mono (subset_insert _ _), layers_weighted c _,
    graded_surjective A α c hc hα s e he h⟩

/-- Theorem 1.1, homology class assertion. Each cap image has finite
dimension. The larger of the two parity sums of the ranks is bounded by
the least relative support size of a representative. -/
theorem parity_bound (A : X.Subcomplex) (α : homology K A m) :
    (∀ d ≤ m, FiniteDimensional K (capImage A α d)) ∧
    max (total A α 0) (total A α 1) ≤ volume A α :=
  ⟨fun d _ => capImage_finite A α d,
    max_le (class_bound A α 0) (class_bound A α 1)⟩

/-- The singular cohomological Betti estimate for a relative class with
injective cap products (the part of duality used for manifolds). -/
theorem singular_betti {Y : Type u} [TopologicalSpace Y] (B : Set Y)
    (α : homology K (singularPair B) m)
    (hd : Dualizing (singularPair B) (representative (singularPair B) α)) :
    let S := TopCat.toSSet.obj (TopCat.of Y)
    (∀ d ≤ m, FiniteDimensional K (Cohomology K S d)) ∧
    max (bettiSum K S m 0) (bettiSum K S m 1) ≤ volume (singularPair B) α :=
  ⟨fun d he => (betti_eq _ α _ (represents _ α).2 hd d he).1,
    max_le (betti_le _ α _ (represents _ α).2 hd 0) (betti_le _ α _ (represents _ α).2 hd 1)⟩

/-- Integral simplicial volume estimate for a singular homology class whose
image over K induces injective cap products. The Euler sum is through degree m. -/
theorem integral_euler (K : Type v) [Field K] {Y : Type u} [TopologicalSpace Y] (B : Set Y)
    (α : homology ℤ (singularPair B) m)
    (hd : Dualizing (singularPair B) (extend K (representative (singularPair B) α))) :
    let S := TopCat.toSSet.obj (TopCat.of Y)
    (∀ d ≤ m, FiniteDimensional K (Cohomology K S d)) ∧
    max (bettiSum K S m 0) (bettiSum K S m 1) ≤ integralVolume (singularPair B) α ∧
    (euler K S m).natAbs ≤ integralVolume (singularPair B) α := by
  obtain ⟨hf, hb⟩ := integral_estimate K _ α hd
  exact ⟨hf, hb, (euler_le K _ _).trans hb⟩

/-- The length inequality in Lemma 2.1, for composition length (possibly infinite). -/
theorem ring_length (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, Module.length R (capImage A α d) ≤
      ∑ j : c.support, Module.length R (R ∙ c j) :=
  length_bound A α c hc hα ε

/-- Proposition 3.1 for successive caps. It suffices that each random
representative gives the same cap class at its step. -/
theorem averaging {n : ℕ} (N : RingSeminorm R) (A : X.Subcomplex)
    (ls : List ℝ) (α : homology R A m) (γ : homology R A n)
    (p : AveragedPath.{u,v,w} N A ls α γ) :
    measuredVolume N A γ ≤ ls.prod * measuredVolume N A α :=
  (averaged_bound N A ls α γ p).1

/-- Corollary 3.2, finite rings, after clearing denominators. -/
theorem finite_shortening {n : ℕ} [Fintype R] (A : X.Subcomplex) (s : ℕ)
    (α : homology R A m) (γ : homology R A n) (p : CapPath R A s α γ) :
    Fintype.card R ^ s * volume A γ ≤ (Fintype.card R - 1) ^ s * volume A α :=
  path_bound A s α γ p

/-- In particular, a nonzero iterated cap over a two-element ring forces
at least 2^s simplices in the support. -/
theorem exponential {n : ℕ} [Fintype R] (hq : Fintype.card R = 2)
    (A : X.Subcomplex) (s : ℕ) (α : homology R A m) (γ : homology R A n)
    (p : CapPath R A s α γ) (hγ : γ ≠ 0) : 2 ^ s ≤ volume A α := by
  have hb := path_bound A s α γ p
  rw [hq, show 2-1=1 by decide, one_pow, one_mul] at hb
  exact (Nat.le_mul_of_pos_right _ (volume_pos A γ hγ)).trans hb

/-- Proposition 3.3 for all normalized ring seminorms, and for support. -/
theorem torsion_shortening {n : ℕ} (N : RingSeminorm R) (hN : N 1 = 1)
    (A : X.Subcomplex) (α : homology R A m) (γ : homology R A n)
    (s : ℕ) (p : TorsionPath R A s α γ) :
    2 ^ s * measuredVolume N A γ ≤ measuredVolume N A α ∧
    2 ^ s * volume A γ ≤ volume A α :=
  ⟨torsion_norm N hN A α γ s p, torsion_support A α γ s p⟩

/-- Corollary 3.4, combining the estimates on a finite field. -/
theorem combined {n : ℕ} [Fintype K] (A : X.Subcomplex) (s : ℕ)
    (α : homology K A m) (γ : homology K A n) (p : CapPath K A s α γ) :
    Fintype.card K ^ s * max (total A γ 0) (total A γ 1) ≤
      (Fintype.card K - 1) ^ s * volume A α :=
  (Nat.mul_le_mul_left _ (parity_bound A γ).2).trans (path_bound A s α γ p)

/-- Corollary 3.2 over the p-adic integers. -/
theorem padic_integers {n p : ℕ} [Fact p.Prime] (A : X.Subcomplex)
    (s : ℕ) (α : homology ℤ_[p] A m) (γ : homology ℤ_[p] A n)
    (path : CapPath ℤ_[p] A s α γ) :
    let N := normRingSeminorm ℤ_[p]
    ((p:ℝ)+1) ^ s * measuredVolume N A γ ≤ (p:ℝ) ^ s * measuredVolume N A α :=
  padic_bound _ _ (fun _ => rfl) A s α γ (to_padic_path A s α γ path)

/-- Corollary 3.2 over the p-adic field, using integral cochain representatives. -/
theorem padic_field {n p : ℕ} [Fact p.Prime] (A : X.Subcomplex)
    (s : ℕ) (α : homology ℚ_[p] A m) (γ : homology ℚ_[p] A n)
    (path : PadicPath (PadicInt.Coe.ringHom (p := p)) A s α γ) :
    let N := normRingSeminorm ℚ_[p]
    ((p:ℝ)+1) ^ s * measuredVolume N A γ ≤ (p:ℝ) ^ s * measuredVolume N A α :=
  padic_bound _ _ (fun _ => rfl) A s α γ path

/-- The nonempty cup products in Corollary 3.2 induce the successive caps
used above. This also applies to the combined statement in Corollary 3.4. -/
theorem cup_to_caps {d : ℕ} (A : X.Subcomplex) (α : homology R A m)
    (s : ℕ) (u : cocycles R X d) (hp : EvenProduct R X s u) (hd : d ≤ m) :
    ∃ γ : homology R A (m-d), cap A (representative A α) d u = γ.val ∧ CapPath R A s α γ := by
  let γ : homology R A (m-d) := ⟨_, cap_is_cycle A _ (represents A α).1 d hd u⟩
  exact ⟨γ, rfl, product_path A α γ s u hp (by omega) rfl⟩

/-- Corollary 2.2, prime divisors. Injectivity is assumed after reduction. -/
theorem prime_bound (A : X.Subcomplex) (c : Chains ℤ X m) (hc : RelativeCycle A c)
    (p : ℕ) [Fact p.Prime] (hd : Dualizing A (extend (ZMod p) c)) :
    (divisible A c p).card + bettiMax (ZMod p) X m ≤ (relativeSupport A c).card :=
  divisible_bound A c hc p hd

/-- Corollary 2.2, equality case. The hypotheses on all prime reductions are
the consequences of duality and universal coefficients used in the paper. -/
theorem extremal (A : X.Subcomplex) (α : homology ℤ A m)
    (c : Chains ℤ X m) (hα : (relations ℤ A m).mkQ c = α.val)
    (hd : ∀ (p : ℕ) [Fact p.Prime], Dualizing A (extend (ZMod p) c))
    (h : ∀ (p : ℕ) [Fact p.Prime], (relativeSupport A c).card ≤ bettiMax (ZMod p) X m) :
    (∀ x ∈ relativeSupport A c, c x = 1 ∨ c x = -1) ∧
    integralVolume A α = (relativeSupport A c).card ∧ volume A α = (relativeSupport A c).card := by
  refine ⟨?_, sign_volume A α c hα hd h⟩
  intro x hx
  simpa using Int.natAbs_eq_iff.mp (all_signs A c (mem_homology_cycle A c α hα) hd h x hx)

/-- The rounding refinement following Corollary 3.4 for an absolute cap
class of positive even dimension over the two-element field. -/
theorem even_rounding {n : ℕ} (s : ℕ) (α : homology (ZMod 2) (⊥ : X.Subcomplex) m)
    (γ : homology (ZMod 2) (⊥ : X.Subcomplex) n) (p : CapPath (ZMod 2) ⊥ s α γ)
    (hn : 0 < n) (he : n % 2 = 0) :
    let b := max (total ⊥ γ 0) (total ⊥ γ 1)
    2 ^ s * (b + b % 2) ≤ volume ⊥ α :=
  rounded s α γ p hn he

/-- Lemma 2.1 for any nonnegative additive dimension function. -/
theorem additive_length {B : Type u} [CommRing B] (L : Dimension B)
    (A : X.Subcomplex) (α : homology B A m) (c : Chains B X m)
    (hc : RelativeCycle A c) (hα : (relations B A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, L.size (capImage A α d) ≤ ∑ j : c.support, L.size ↥(B ∙ c j) :=
  general_length L A α c hc hα ε

/-- The twisted cap image is the image of the induced map on cohomology. -/
theorem local_descends {t : ℕ} (S : Transport X R t) (A : X.Subcomplex)
    (α : homology R A m) (d : ℕ) (hd : d ≤ m) :
    ∃ f : S.LocalCohomology d →ₗ[R] S.localHomology A (m-d),
      (∀ c : Chains R X m, (relations R A m).mkQ c = α.val →
        ∀ a : (S.diff d).ker, (f ((S.localCob d).mkQ a)).val = S.capL A c d a) ∧
      f.range.map (S.localHomology A (m-d)).subtype = S.image A α d :=
  S.descends A α d hd

/-- Proposition 2.3 for arbitrary additive length and arbitrary monodromy. -/
theorem local_additive {B : Type u} [CommRing B] {t : ℕ} (S : Transport X B t)
    (L : Dimension B) (A : X.Subcomplex) (α : homology B A m) (c : Chains B X m)
    (hc : RelativeCycle A c) (hα : (relations B A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, L.size (S.image A α d) ≤ t * ∑ j : c.support, L.size ↥(B ∙ c j) :=
  S.general_length L A α c hc hα ε

/-- Proposition 2.3 for composition length, including separate universes. -/
theorem local_length {t : ℕ} (S : Transport X R t) (A : X.Subcomplex)
    (α : homology R A m) (c : Chains R X m) (hc : RelativeCycle A c)
    (hα : (relations R A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, Module.length R (S.image A α d) ≤
      t * ∑ j : c.support, Module.length R (R ∙ c j) :=
  S.length_bound A α c hc hα ε

/-- Over fields the rank inequality involves the least relative support. -/
theorem local_field {t : ℕ} (S : Transport X K t) (A : X.Subcomplex)
    (α : homology K A m) (ε : ℕ) :
    (∀ d, FiniteDimensional K (S.image A α d)) ∧
    ∑ d ∈ degrees m ε, Module.finrank K (S.image A α d) ≤ t * volume A α :=
  ⟨S.finite_image A α, S.field_bound A α ε⟩

/-- The twisted Betti consequence uses the injective part of duality. -/
theorem local_betti {t : ℕ} (S : Transport X K t) (A : X.Subcomplex)
    (α : homology K A m) (ε : ℕ)
    (h : ∀ d, d ≤ m → ∀ a : (S.diff d).ker,
      S.capL A (representative A α) d a = 0 → a ∈ S.localCob d) :
    ∑ d ∈ degrees m ε, Module.finrank K (S.LocalCohomology d) ≤ t * volume A α :=
  S.dual_bound A α ε h

/-- Proposition 4.1. A nonzero class of exact support 2^n in top-degree
singular homology of complex projective n-space over the binary field. -/
theorem projective_volume (n : ℕ) (hn : 0 < n) :
    ∃ α : homology (ZMod 2) (⊥ : (Projective.singular n).Subcomplex) (2*n),
      α ≠ 0 ∧ volume ⊥ α = 2^n :=
  ⟨Projective.Join.alpha n, Projective.Join.exact_volume n hn⟩

section
open MeasureTheory
variable {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]

/-- Equivariant caps use right multiplication on the target and
conjugation on the source. No injectivity of capping is needed. -/
theorem crossed_descends (G : Deck A Γ D) (b : Deck.Ch D X m) (hb : G.isCycle b)
    (d : ℕ) (hd : d ≤ m) :
    ∃ f : G.Coh d →ₗ[D] G.hom (m-d),
      (∀ c : Deck.Ch D X m, G.homologous c b →
        ∀ a : G.coc d, (f ((G.cob d).mkQ a)).val = G.cap c d a) ∧
      f.range.map (G.hom (m-d)).subtype = (G.cap b d).range :=
  G.descends b hb d hd

/-- Noncommutative rank estimate before applying the trace. -/
theorem crossed_rank (G : Deck A Γ D) (L : Dimension D) (b c : Deck.Ch D X m)
    (hc : G.isCycle c) (heq : G.homologous c b) (ε : ℕ) :
    G.parity L b ε ≤ ∑ j : c.support, L.size ↥(D ∙ c j) :=
  G.dimension_bound L b c hc heq ε

/-- The measured estimate on an integral class with given lifted representative. -/
theorem measured_cap (G : Deck A Γ D) {μ : Measure Ω} (P : G.Crossed μ)
    (b : Chains ℤ X m) (L : Dimension D) (htr : Deck.TraceLaw L μ P.ι) (ε : ℕ) :
    G.parity L (Deck.fromInt D b) ε ≤ P.massInf b (Deck.supportCost μ) :=
  P.cap_bound b L htr ε

/-- Theorem 5.1, with dimension, trace and duality inputs explicit. -/
theorem measured_betti (G : Deck A Γ D) {μ : Measure Ω} [IsProbabilityMeasure μ] (P : G.Crossed μ)
    (b : Chains ℤ X m) (hb : G.BaseCycle b) (h : G.Dual (Deck.fromInt D b))
    (L : Dimension D) (htr : Deck.TraceLaw L μ P.ι) :
    max (G.betti L m 0) (G.betti L m 1) ≤ P.massInf b (Deck.supportCost μ) ∧
      P.massInf b (Deck.supportCost μ) ≤ P.massInf b (Deck.integralCost μ) ∧
      P.massInf b (Deck.integralCost μ) ≤ ∑ j ∈ b.support, ((b j).natAbs : ENNReal) :=
  ⟨(P.measured b h L htr).1, P.support_mass b, P.mass_base b hb⟩
end

open CategoryTheory

/-- Proposition 4.2 with fibre integration and the independent part
of Leray–Hirsch as inputs. Here s = k−1 and D is the fibre generator degree. -/
theorem projective_bundle {N D s i : ℕ} {Y : SSet.{u}} [Fintype K]
    (a : cocycles K X D) (f : X ⟶ Y)
    (α : homology K (⊥ : X.Subcomplex) N)
    (β : homology K (⊥ : Y.Subcomplex) (N-s*D))
    (h : s*D ≤ N) (hd : 0 < D) (he : D%2=0)
    (hc : Dualizing ⊥ (representative ⊥ α)) (hf : Fibre (s:=s) a f α β)
    (hl : Leray a f N s) (hi : i ≤ s) :
    Fintype.card K ^ s * volume ⊥ β ≤ (Fintype.card K - 1) ^ s * volume ⊥ α ∧
    Fintype.card K ^ i * ((s+1-i) * bettiMax K Y (N-s*D)) ≤
      (Fintype.card K - 1) ^ i * volume ⊥ α :=
  Tower.bundle a f α β h hd he hc hf hl hi

/-- The ranks in Corollary 3.4 are the ranks of cup multiplication
on cohomology under the injective part of duality. -/
theorem multiplication_rank {d e : ℕ} (A : X.Subcomplex) (α : homology K A m)
    (a : cocycles K X d) (β : homology K A (m-d)) (h : d+e ≤ m)
    (hc : cap A (representative A α) d a = β.val)
    (hd : Dualizing A (representative A α)) :
    ∃ f : Cohomology K X e →ₗ[K] Cohomology K X (d+e),
      (∀ a' : cocycles K X d, (coboundaries K X d).mkQ a' = (coboundaries K X d).mkQ a →
        ∀ (b : cocycles K X e) (u : cocycles K X (d+e)), Cup a' b u →
        f ((coboundaries K X e).mkQ b) = (coboundaries K X (d+e)).mkQ u) ∧
      Module.finrank K f.range = Module.finrank K (capImage A β e) :=
  multiply_eq A α a β h hc hd

/-- The universal coefficient identification over a field with its
chain-level evaluation formula. No dimension restriction. -/
theorem evaluation_duality (K : Type v) [Field K] (X : SSet.{u}) (d : ℕ) :
    ∃ E : Cohomology K X d ≃ₗ[K] (homology K (⊥ : X.Subcomplex) d →ₗ[K] K),
      ∀ a : cocycles K X d, ∀ (c : Chains K X d) (x : homology K (⊥ : X.Subcomplex) d),
      (relations K ⊥ d).mkQ c = x.val →
      E ((coboundaries K X d).mkQ a) x = Finsupp.linearCombination K a.val c :=
  Absolute.pairing K X d

/-- Homological form of the second assertion of Theorem 1.1. -/
theorem betti_bound (A : X.Subcomplex) (α : homology K A m)
    (hd : Dualizing A (representative A α)) :
    (∀ d ≤ m, FiniteDimensional K (homology K (⊥ : X.Subcomplex) d)) ∧
    ∀ ε, ∑ d ∈ degrees m ε, Module.finrank K (homology K (⊥ : X.Subcomplex) d) ≤ volume A α :=
  homological A α hd

/-- The rank of the cup pairing, using the dual of relative homology. -/
theorem pairing_rank (A : X.Subcomplex) (α : homology K A m) (d : ℕ) (hd : d ≤ m) :
    ∃ B : Cohomology K X d →ₗ[K] ((homology K A (m-d) →ₗ[K] K) →ₗ[K] K),
      Module.finrank K B.range = Module.finrank K (capImage A α d) ∧
      (∀ l : homology K A (m-d) →ₗ[K] K,
        ∃ w : ModBoundaries K A (m-d) →ₗ[K] K, w.comp (homology K A (m-d)).subtype = l) ∧
      (∀ v : X _⦋m-d⦌ → K, Closed K v → (∀ x ∈ A.obj _, v x = 0) →
        ∃ w : ModBoundaries K A (m-d) →ₗ[K] K, ∀ x, w (classOf K A x) = v x) ∧
      ∀ (c : Chains K X m), (relations K A m).mkQ c = α.val →
      ∀ (a : cocycles K X d) (w : ModBoundaries K A (m-d) →ₗ[K] K),
      B ((coboundaries K X d).mkQ a) (w.comp (homology K A (m-d)).subtype) =
        ∑ j : c.support, (c j * a.val (front d j.val)) * w (classOf K A (back (m-d) j.val)) :=
  pairing A α d hd


/-- Proposition 4.1. The unique nonzero mod-two class in degree 2n
has least support 2^n. Higher homology vanishes. -/
theorem projective_fundamental (n : ℕ) :
    (∃ α : homology (ZMod 2) (⊥ : (Projective.singular n).Subcomplex) (2*n),
      α ≠ 0 ∧ volume ⊥ α = 2^n ∧ ∀ β, β ≠ 0 → β = α) ∧
    ∀ m > 2*n, ∀ γ : homology (ZMod 2) (⊥ : (Projective.singular n).Subcomplex) m, γ = 0 := by
  exact ⟨Top.fundamental n,Top.vanish n⟩


/-- Poincaré duality for complex projective n-space over the binary field,
including the value of the cap isomorphism on any representatives. -/
theorem projective_duality (n d : ℕ) (h : d ≤ 2*n)
    (α : homology (ZMod 2) (⊥ : (Projective.singular n).Subcomplex) (2*n)) (p : α ≠ 0) :
    let S := Projective.singular n
    ∃ E : Cohomology (ZMod 2) S d ≃ₗ[ZMod 2] homology (ZMod 2) (⊥ : S.Subcomplex) (2*n-d),
      ∀ c : Chains (ZMod 2) S (2*n), (relations (ZMod 2) ⊥ (2*n)).mkQ c = α.val →
      ∀ a : cocycles (ZMod 2) S d, (E ((coboundaries (ZMod 2) S d).mkQ a)).val =
        cap ⊥ c d a := by
  exact Top.duality n d h α p


section
open Trace MeasureTheory
open scoped ENNReal
variable {H J : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra J} {ξ : H} {η : J} {c : ℕ → ℕ}
/-- Finite cohomology after changing operator algebras. Both sides
are computed by the same harmonic projection in the source. -/
theorem trace_comparison {n k : ℕ} (a : Mat (Alg A) n m) (b : Mat (Alg A) m k)
    (hz : ∀ i j, ∑ l, a i l * b l j = 0)
    {f : Alg A →⋆ₐ[ℂ] Alg B} (h : Preserves f ξ η)
    {L : Dimension (Alg B)} (hn : Normalized L η) :
    L.size (Trace.Coh (Trace.lift f.toRingHom a) (Trace.lift f.toRingHom b)) =
      trKer (harm a b) ξ ∧
    ∀ M : Dimension (Alg A), Normalized M ξ → M.size (Trace.Coh a b) = trKer (harm a b) ξ := by
  refine ⟨cohomology_trace a b hn h hz,?_⟩
  intro M hm
  rw [harm_size _ _ hm hz,ker_trace_self hm]

/-- Theorem 5.1 for any nonempty family of measured realizations of one
finite model. A singleton gives the bounds for an individual action. -/
theorem foliated {U : X.Subcomplex} {Γ : Type u} [Group Γ] (b : Chains ℤ X m)
    (a : Diff (Alg A) c) (ha : ComplexUpTo a m) {ι : Type v} [Nonempty ι]
    {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] {F : ι → Type u} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    {C : ∀ i, VonNeumannAlgebra (F i)} (G : ∀ i, Deck U Γ (Alg (C i)))
    (P : ∀ i, (G i).Crossed (μ i)) (hb : ∀ i, (G i).BaseCycle b)
    {y : ∀ i, F i} {f : ∀ i, Alg A →⋆ₐ[ℂ] Alg (C i)} {L : ∀ i, Dimension (Alg (C i))}
    (hn : ∀ i, Normalized (L i) (y i)) (h : ∀ i, Preserves (f i) ξ (y i))
    (hi : ∀ i, Integrates (P i).ι (y i) (μ i)) (hc : ∀ i, Cellular (G i) a (f i) m)
    (hd : ∀ i, (G i).Dual (Deck.fromInt (Alg (C i)) b)) :
    let S := ⨅ i, (P i).massInf b (Deck.supportCost (μ i))
    let I := ⨅ i, (P i).massInf b (Deck.integralCost (μ i))
    let M := max (Trace.parity a ξ m 0) (Trace.parity a ξ m 1)
    ENNReal.ofReal |Trace.euler c m| ≤ M ∧ M ≤ S ∧ S ≤ I ∧
      I ≤ ∑ j ∈ b.support, ((b j).natAbs : ℝ≥0∞) := by
  let i := Classical.arbitrary ι
  exact ⟨euler_bound a ha (hn i) (h i), le_iInf fun j =>
    Trace.measured (G j) (P j) b ha (hn j) (h j) (hi j) (hc j) (hd j),
    iInf_mono fun j => (P j).support_mass b,
    iInf_le_of_le i ((P i).mass_base b (hb i))⟩

end

/-- Relative universal coefficients over a field in arbitrary dimensions. -/
theorem relative_evaluation (A : X.Subcomplex) (d : ℕ) :
    ∃ E : Relative.Coh K A d ≃ₗ[K] (homology K A d →ₗ[K] K),
      ∀ a : Relative.coc K A d, ∀ (c : Chains K X d) (x : homology K A d),
      (relations K A d).mkQ c = x.val →
      E ((Relative.cob K A d).mkQ a) x = Finsupp.linearCombination K a.val c := by
  exact Relative.pairing K A d

/-- Rank of the absolute-relative cup pairing evaluated on the relative class. -/
theorem relative_cup_rank (A : X.Subcomplex) (α : homology K A m) (d : ℕ) (hd : d ≤ m) :
    ∃ B : Cohomology K X d →ₗ[K] (Relative.Coh K A (m-d) →ₗ[K] K),
      Module.finrank K B.range = Module.finrank K (capImage A α d) ∧
      ∀ (c : Chains K X m), (relations K A m).mkQ c = α.val →
      ∀ (a : cocycles K X d) (v : Relative.coc K A (m-d)),
      B ((coboundaries K X d).mkQ a) ((Relative.cob K A (m-d)).mkQ v) =
        ∑ j : c.support, (c j * a.val (front d j.val)) * v.val (back (m-d) j.val) := by
  exact Relative.cup_rank A α d hd

end
end CapVolume
