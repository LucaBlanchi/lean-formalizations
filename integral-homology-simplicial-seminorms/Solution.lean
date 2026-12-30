module

public import Proofs

@[expose] public section

namespace ZeroSeminorm

open Bar Digits

noncomputable section
universe u v w y z
variable {C₀ : Type u} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {C' : Type w} [NormedAddCommGroup C'] [NormedSpace ℝ C']
  {T' : Type y} [NormedAddCommGroup T'] [NormedSpace ℝ T']
  {ι : Type z} [Fintype ι]

/-- A bounded section for exact cohomology under finite-test extension estimates. -/
theorem bounded_section (b : T →L[ℝ] C₀) (b' : T' →L[ℝ] C')
    (i : C₀ →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t))
    (Θ : (C₀ →ₗ[ℝ] ℝ) →ₗ[ℝ] C' →ₗ[ℝ] ℝ)
    (restrict : ∀ (f : C₀ →ₗ[ℝ] ℝ) (u : T →L[ℝ] ℝ), (∀ t, f (b t) = u t) →
      ∃ g : C₀ →L[ℝ] ℝ, ∀ t, Θ f (i (b t)) - u t = g (b t))
    (bounded : ∀ f : C₀ →L[ℝ] ℝ, ∃ g : C' →L[ℝ] ℝ, ∀ c, Θ f.toLinearMap c = g c)
    (v : ι → C₀) (M : ℝ) (hM : 0 ≤ M)
    (estimate : ∀ (f : C₀ →ₗ[ℝ] ℝ) (u : T →L[ℝ] ℝ), (∀ t, f (b t) = u t) →
      ∀ t', ‖Θ f (b' t')‖ ≤ M * (‖u‖ + ‖fun l => f (v l)‖) * ‖t'‖) :
    ∃ S : EH b →L[ℝ] EH b', ∀ x, restrictEH b b' i j h (S x) = x := by
  exact restriction b b' i j h Θ restrict bounded v M hM estimate

/-- A two-generator subgroup containing the doubly diagonal copy. -/
theorem diagonal_embedding (P : Type*) [Group P] [Countable P] :
    ∃ φ : FTwo →* Wreath (Wreath P), ∀ p : P, diag2 P p ∈ φ.range := by
  exact two_generators P

/-- The embedding admits a contractive cochain extension inducing split maps on classes. -/
theorem countable_retract (P : Type*) [Group P] [Countable P] :
    ∃ (φ : FTwo →* Wreath (Wreath P)) (ι : P →* φ.range) (F : CochainMap P φ.range),
      Function.Injective ι ∧
      ∀ n : ℕ, Function.LeftInverse ((pull ι).lift n) (F.lift n) := by
  exact countable_extension P

/-- Contractive retraction from the free group, assuming the deflation theorem. -/
theorem free_reduction (P : Type*) [Group P] [Countable P] (n : ℕ) (d : Deflation P n) :
    ∃ (S : HBound P n →L[ℝ] HBound FTwo n) (R : HBound FTwo n →L[ℝ] HBound P n),
      (∀ x, ‖S x‖ ≤ ‖x‖) ∧ (∀ x, ‖R x‖ ≤ ‖x‖) ∧ Function.LeftInverse R S := by
  exact free_retract P n d

variable {G : Type u} [Group G] {P : Type v} [Group P] {X : Type w} [MulAction P X]
  {H : Type y} [Group H] {n : ℕ}

/-- Independent zero-seminorm classes from Stokes and the level-chain input. -/
theorem cover_classes {b : T →L[ℝ] C₀} (d : CoverData b) : Large (EH b) := by
  exact d.continuum

/-- The cyclic-cover conclusion for a countable free deck action with the geometric input. -/
theorem orbit_dimension [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) : Conclusion P n := by
  obtain ⟨p,hp⟩ := orbit_map free
  obtain ⟨a⟩ := ‹Nonempty X›
  exact conclusion (Orbit.orbit_cover a p hp n d)

/-- A continuous section on exact bar cohomology from the FPS estimates. -/
theorem section_fps (φ : H →* G) (n : ℕ) (d : FPS φ n) :
    ∃ S : EH (bd H n) →L[ℝ] EH (bd G n), ∀ x,
      restrictEH (bd H n) (bd G n) (induced φ n) (induced φ (n+1)) (induced_bd φ) (S x) = x := by
  exact fps_section φ n d

/-- Theorem F, free quotient case, under the geometric and deflation inputs. -/
theorem free_quotients [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) (mz : Deflation P n)
    (π : G →* FTwo) (surj : Function.Surjective π) : Conclusion G n := by
  exact conclusion_quotient free d mz π surj

/-- Theorem F, embedded subgroup case, with the additional FPS input. -/
theorem embedded_case [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) (mz : Deflation P n)
    (π : H →* FTwo) (surj : Function.Surjective π) (φ : H →* G)
    (fps : FPS φ n) : Conclusion G n := by
  exact conclusion_embedded free d mz π surj φ fps

open Diagonal
variable {E : Type} [Group E]

/-- Lemma 4.1. Contractive cochain extension preserving marked vanishing and lifting primitives. -/
theorem diagonal_cocycles {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, Amalgam.almost (v i).range)
    (hn : 1 ≤ n) : ∃ T S, SectionLaws (n:=n) ((star v).comp (embedding E)) T S := by
  exact star_extension v hv hm hn

/-- Lemma 4.1. Isometric section on full bar cohomology preserving ordinary exactness. -/
theorem diagonal_isometry {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, Amalgam.almost (v i).range)
    (hn : 1 ≤ n) : hasSection ((star v).comp (embedding E)) (n+1) := by
  exact isometric_section v hv hm hn

/-- Section 7. Two generators with injection for all coefficient rings, real isometry and cohomological section and defect-preserving extension. -/
theorem perfect_compression (E : Type) [Group E] [Countable E] (h : commutator E = ⊤) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
    ∃ j : E →* K, Function.Injective j ∧
      (∀ R : Type, ∀ [CommRing R], ∀ n, homology_injective j R n) ∧
      (∀ n, ∀ x : Bar.C E n, cost (induced j n x) = cost x) ∧
      (∀ n, Diagonal.hasSection j n) ∧ extendsDefect j ∧ isometric j := by
  exact Digits.strengthened E h

open FiniteControl

/-- Lemma 4.1. Finite presentation of the three-leaf amalgam. -/
theorem diagonal_presentation [Group.FG E] (hE : commutator E = ⊤) (hs : Splits E)
    {J : I → Type} [∀ i, Group (J i)] [∀ i, Group.IsFinitelyPresented (J i)]
    (v : ∀ i, Double E →* J i) : targetFP (star v) := by
  exact finite_star hE hs v

/-- Lemma 4.1. Split injections via a retraction of bar chains with arbitrary commutative coefficients. -/
theorem diagonal_homology {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (R : Type) [CommRing R] :
    Cut.split ((star v).comp (embedding E)) R := by
  exact Cut.split_star v hv R

/-- Lemma 4.1 and Section 7. Exact preservation of the simplicial seminorm on real bar cycles of degree at least three. -/
theorem diagonal_real_cost {J : Diagonal.I → Type} [∀ i, Group (J i)] (v : ∀ i, Diagonal.Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, Diagonal.Amalgam.almost (v i).range)
    (hn : 1 ≤ n) (x : Bar.C E (n+2)) (hx : bd E (n+1) x = 0) :
    cost (induced ((Diagonal.star v).comp (Diagonal.embedding E)) _ x) = cost x := by
  exact Cut.real_isometry v hv hm hn x hx

/-- Section 7. Two generators with ordinary exactness in degree three for any countable group. -/
theorem arbitrary_compression (E : Type) [Group E] [Countable E] :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
    ∃ j : E →* K, Function.Injective j ∧ Diagonal.hasSection j 2 ∧
      ∃ F : Bar.CochainMap E K, (∀ n, Function.LeftInverse ((Bar.pull j).lift n) (F.lift n)) ∧
        ∀ f ∈ Exact (Bar.bd E 2), F.act 3 f ∈ Exact (Bar.bd K 2) := by
  exact Obstruction.arbitrary_compression E

/-- Theorem D. Full distance obstruction for a recursively presented two-generator group. -/
theorem degree_three :
    ∃ R : Set (List (Bool × Bool)), Words.CE R ∧
      let K := PresentedGroup (FreeGroup.mk '' R)
      ∃ π : Digits.FTwo →* K, Function.Surjective π ∧
      ∃ T : Obstruction.Seq →ₗᵢ[ℝ] EH (Bar.bd K 2), ∀ (a : Obstruction.Seq) (J : Type) [Group J]
        [Group.IsFinitelyPresented J] (u : K →* J) (X : EH (Bar.bd J 2)),
        ‖a‖ ≤ ‖T a - Obstruction.pull u X‖ := by
  obtain ⟨L,T,ht,h⟩ := Vol.experiment
  let V := Boundaries (Bar.bd (Vol.K L) 2)
  let W := V.mkQ.comp T
  have he (a : Obstruction.Seq) : ‖W a‖ = ‖a‖ := by
    refine le_antisymm ((Submodule.Quotient.norm_mk_le _ _).trans (ht a)) ?_
    have hh := Vol.apart (1 : Vol.K L →* FreeGroup Bool) (h a) 0
    rw [map_zero,sub_zero] at hh
    exact hh
  exact ⟨Vol.rel L,Vol.rel_ce L,Vol.proj L,PresentedGroup.mk_surjective _,
    ⟨W,he⟩,fun a _ _ _ u X => Vol.apart u (h a) X⟩

open Encoding

/-- Lemma 13.1. A compact shift with a Boolean extension test and prescribed invariant-measure averages. -/
theorem shift_encoding (D : Data) : IsCompact (space D) ∧
    (∀ k : ℤ, ∀ x ∈ space D, shift k x ∈ space D) ∧
    (∀ n z, accepts D n z = true ↔ ∃ x ∈ space D, capture n x z) ∧
    encoded D = body D := by
  exact Encoding.encoding D

/-- Lemma 13.1. A Boolean test on arbitrary finite patterns. -/
theorem shift_occurrence (D : Data) (p : Pattern) :
    occurs D p = true ↔ ∃ x ∈ space D, ∀ a ∈ p, x a.1 a.2.1 = a.2.2 := by
  exact Encoding.finite_test D p

open Filter Topology Words Polar

/-- Theorem B, necessary conditions for all finitely presented groups. -/
theorem computable_cost (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    (Homology G 0).FG ∧ (Homology G 1).FG ∧ (∀ x : Bar.C G 1, Digits.cost x = 0) ∧
    ∃ c : (n : ℕ) → ℕ → Digits.Chains ℤ G (n+1),
      (∀ n, Set.range (c n) = LinearMap.ker (lower G ℤ n)) ∧
      CE (fun a : ℕ × Form => ∃ y, lower G ℤ (a.1+1) y = evaluate (c a.1) a.2) ∧
      ∃ r : (ℕ × Form) → ℕ → Fraction, Primrec₂ r ∧ ∀ a,
        Antitone (amount ∘ r a) ∧
        Tendsto (amount ∘ r a) atTop (𝓝 (Digits.cost (real (evaluate (c a.1) a.2)))) := by
  exact Words.presented_homology G

open Polar
variable {A : Type} [AddCommGroup A]

/-- Strengthened Lemma 13.1. Exact recovery of the seminorm and purity modulo torsion for integer coboundaries. -/
theorem shift_faithful (N : AddGroupSeminorm A) (g : ℕ → A)
    (hom : ∀ (k : ℤ) a, N (k • a) = |(k:ℝ)| * N a)
    (hr : CE (fun v => evaluate g v = 0)) (b : Form → ℕ → Fraction)
    (hb : limits N g b) :
    ∃ r : Form → ℕ → Bool, Primrec₂ r ∧
      ∀ v : Form, IsGreatest ((fun y => evaluate y v) '' encoded (arrange b r)) (N (evaluate g v)) ∧
       ((∃ F, Polar.derivative (arrange b r) v F) ↔ ∃ k : ℤ, k ≠ 0 ∧ k • evaluate g v = 0) ∧
       ((∀ x : A, ∃ u : Form, ∃ d : ℤ, d ≠ 0 ∧ d • (x - evaluate g u) = 0) →
        ∀ m : ℕ, divisible (arrange b r) v m ↔
         ∃ a : A, ∃ k : ℤ, k ≠ 0 ∧ k • (evaluate g v - m • a) = 0) := by
  exact Polar.faithful N g hom hr b hb

end
end ZeroSeminorm
