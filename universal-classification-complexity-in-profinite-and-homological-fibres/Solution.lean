module

public import Proofs

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid CategoryTheory ProfiniteGrp ProfiniteCompletion

/-- Section 2. A finitely presented overgroup without finite quotients and with a marker. -/
theorem invisible_overgroup (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : Infinite K)
      (i : G →* K) (z : K), Function.Injective i ∧ z⁻¹ ≠ z ∧ Invisible K := by
  exact overgroup G

/-- Section 3. Rigidity of integral intertwiners on finite-index subgroups. -/
theorem rigid_action (Y : Type) [Finite Y] (hy : 3 ≤ Nat.card Y) :
    ∃ σ : FreeGroup Y →* MulAut Plane, Special σ ∧ Rigid σ := by
  exact representation Y hy

/-- Theorem A. Primitive recursive encoding of the word problem of any finite presentation. -/
theorem encode_words {n : ℕ} (S : Set (FreeGroup (Fin n))) [Finite S] :
    ∃ (Y : Type) (_ : Finite Y) (m : ℕ) (_ : Base Y ≃* FreeGroup (Fin m))
      (ρ : FreeGroup (Fin n) → Base Y →* MulAut RankFour),
      FiniteRecipe ρ ∧ Classifies (PresentedGroup.mk S) ρ ∧
      ∀ b : Base Y, ∀ p : RankFour, ∃ f : List (Fin n × Bool) → Code,
        Primrec f ∧ ∀ w, read4 (f w) = ρ (FreeGroup.mk w) b p := by
  exact effective S

/-- Every c.e. equivalence relation is equality on a primitive recursive sequence of
words in a finitely presented group. -/
theorem all_word_problems (E : ℕ → ℕ → Prop) (e : Equivalence E)
    (h : REPred (fun p : ℕ × ℕ => E p.1 p.2)) : Machine.WordModel E := by
  exact Machine.realize_words E e h

/-- Theorem A. One universal c.e. equivalence relation, one free rank and one
profinite genus. Both the monodromy and the relator lists are primitive recursive. -/
theorem theorem_A : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧ Machine.FreeFamily E := by
  exact Machine.universal_free

/-- Theorem B, group assertion. The same actions work on the free base and via
the handlebody projection. Even a single fixed member has undecidable class. -/
theorem theorem_B_groups : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧ Surface.Both E ∧
    ∃ k : ℕ, ¬ ComputablePred (E k) := by
  exact Surface.surface

/-- The linearity assertion following Theorem A. -/
theorem affine_embedding {Y : Type} [Finite Y] {ρ : ℕ → Base Y →* MulAut RankFour}
    (h : Machine.Blocks ρ) (k : ℕ) :
    ∃ j : Machine.Split (ρ k) →* Matrix.SpecialLinearGroup (Fin 7) ℤ, Function.Injective j := by
  exact Affine.embedding h k

/-- Sections 10–13. Classification, virtual direct indecomposability, split
retractions and simultaneous matching on finite diagrams for the dilated groups. -/
theorem dilated_retracts : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧
    Surface.Both E ∧ Dilation.Retracts E := by
  exact Dilation.universal_retracts

/-- Section 5. Contractive descent and relative comparison for any indexed
family pulled back along a surjection with abelian kernel. -/
theorem abelian_inflation {G D : Type} [Group G] [Group D] (p : G →* D)
    (hp : Function.Surjective p) (h : ∀ x y : p.ker, x*y = y*x) :
    Bounded.IsometricComparison p ∧ Bounded.Relative p := by
  exact ⟨Bounded.abelian hp h,Bounded.relative (Bounded.abelian hp h)⟩

/-- Sections 5 and 13. One common comparison per finite diagram and
a simultaneous comparison on all pullbacks from the retract. -/
theorem bounded_diagrams {A P D : Type} [CommGroup A] [Group P] [Group D]
    {q : P →* D} {α β : P →* MulAut A} (h : Dilation.Diagrams q α β) :
    Dilation.BoundedDiagrams q α β := by
  exact Dilation.compare_diagrams h

/-- The same universal relation and actions in A and B admit bounded ring
comparisons on any finite diagram of covers. -/
theorem compared_families : ∃ E, Machine.Universal E ∧ Surface.Compared E := by
  exact ⟨Machine.ce,Machine.ce_universal,Surface.compared (Machine.realize_words Machine.ce Machine.ce_equiv Machine.ce_re)⟩

/-- Sections 5 and 13, dual stable commutator length. The same bijection
works for every member of any prescribed finite diagram. -/
theorem chain_diagrams {A P D : Type} [CommGroup A] [Group P] [Group D]
    {E : ℕ → ℕ → Prop} {α : ℕ → P →* MulAut A} {q : P →* D}
    (h : Dilation.Groups E q α) (i j : ℕ) :
    Dilation.ChainDiagrams (Ext (α i)) (Ext (α j)) := by
  exact Dilation.chain_diagrams h i j

/-- Sections 11 and 13. One tower per group, with eventual absence of fixed
cosets. Each comparison matches all levels and all pullbacks from the retract. -/
theorem farber_towers : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧
    Surface.Both E ∧ Tower.Prescribed E := by
  exact Tower.tower_family

/-- Sections 5 and 13. One comparison on every split level of the tower,
with a uniform primitive on the relative cone for arbitrary subfamilies. -/
theorem split_comparisons {A B : Type} [CommGroup A] [Group B] (α β : B →* MulAut A) :
    Tower.Sections α β ∧ Tower.ProductTransfer α ∧ Tower.ProductTransfer β := by
  exact ⟨Tower.sections α β,Tower.product_transfer α,Tower.product_transfer β⟩

/-- Theorem D, positivity on every finite cover in the family with a
surface retract. The integral two-cycle is measured against all real boundaries. -/
theorem positive_surface_covers : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧
    Surface.Both E ∧ Tower.Prescribed E ∧ Euler.DFamily E := by
  exact Euler.universal_positive

/-- Section 5. The comparison for abelian kernels preserves the real
simplicial seminorm, measured on finite bar chains modulo all boundaries. -/
theorem abelian_seminorm {G D : Type} [Group G] [Group D] (p : G →* D)
    (hp : Function.Surjective p) (hc : ∀ x y : p.ker, x*y = y*x) :
    Ordinary.Chains.Isometry p := by
  exact Ordinary.Chains.seminorm (Bounded.abelian hp hc)

/-- Scalar descent for a central doubling direction, on all finite
covers over the rationals and on those retaining the direction integrally. -/
theorem scalar_homology {A B : Type} [CommGroup A] [Group B] [IsMulTorsionFree A]
    {j : RankFour →* A} {α : B →* MulAut A} {w : B} (h : Dilation.Localized j)
    (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) : Ordinary.Projected α w := by
  exact Ordinary.scalar_comparison h hw ha

/-- The projections here have target the projected base of the cover,
including the auxiliary free factors. The middle quotient is common
to the family and the doubling direction is fixed. -/
theorem projected_families : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧
    Surface.Both E ∧ Tower.ProjectedFamilies E ∧ Euler.DSpecial E := by
  exact Euler.universal_projected

/-- Sections 8, 12 and 13, for constant coefficients on any finite
diagram. The common arrows p and p' give the same stabilized images
in integral homology and have identical kernels on cohomology. -/
theorem integral_diagrams {A B D I : Type} [CommGroup A] [Group B] [Group D]
    [Finite I] [IsMulTorsionFree A] {α β : B →* MulAut A} {j : RankFour →* A}
    {q : B →* D} {e : Hat (Ext α) ≅ Hat (Ext β)} (h : Dilation.Localized j)
    {w : B} (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) (hb : ∀ a, β w a = a^2)
    (ht : Tower.Approximates q α β e) (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex] :
    Ordinary.IntegralDiagram e L := by
  exact Ordinary.integral_diagram h hw ha hb ht L

/-- Sections 9 and 12 on finite diagrams. One simultaneous choice works for
all degrees and any finite list of finitely generated abelian local systems.
The condition on the lift of doubling holds for the projected families. -/
theorem local_diagrams {A B D I : Type} [CommGroup A] [Group B] [Group D]
    [Finite I] [IsMulTorsionFree A] {α β : B →* MulAut A} {j : RankFour →* A}
    {q : B →* D} {e : Hat (Ext α) ≅ Hat (Ext β)} (h : Dilation.Localized j)
    {w : B} (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) (hb : ∀ a, β w a = a^2)
    (fix : ∀ b : B ≃* B, (∀ x, q (b x) = q x) → b w = w)
    (ht : Tower.Approximates q α β e) (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex]
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddGroup.FG (X i)]
    (r : ∀ i, Ordinary.Twisted.Act (L i) (X i)) : Ordinary.Twisted.LocalDiagram e L r := by
  exact Ordinary.Twisted.local_diagram h hw ha hb fix ht L r

/-- End space in terms of finite-boundary cuts. This applies to every
finite-index subgroup in the free, surface and dilated families. -/
theorem one_ended_covers {A B : Type} [CommGroup A] [Group B] [IsMulTorsionFree A]
    {α : B →* MulAut A} (j : RankFour →* A) (hj : Function.Injective j)
    (U : Subgroup (Ext α)) [U.FiniteIndex] : Tower.OneEnd U := by
  exact Tower.one_end j hj U

/-- Section 15. Every nontrivial kernel in a residually finite group
produces a finite cover where integral first homology detects it. -/
theorem homology_obstruction {G D : Type} [Group G] [Group D] [Group.ResiduallyFinite G]
    (p : G →* D) (x : G) (hx : x ≠ 1) (hk : p x = 1) :
    ∃ U : Subgroup G, U.FiniteIndex ∧ ∃ z : Ordinary.Chains.C U ℤ, Ordinary.Chains.Closed 1 z ∧
      Ordinary.Chains.push ℤ (p.comp U.subtype) z = 0 ∧ ¬ ∃ y, Ordinary.Chains.bd ℤ 2 y = z := by
  exact Ordinary.Chains.obstruction p x hx hk

/-- Equivariant coefficient pairings are detected by the common quotient.
The Alexander–Whitney product descends to classes and commutes with inflation. -/
theorem local_products {G D M N P : Type} [Group G] [Group D]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] (p : G →* D) (hp : Function.Surjective p)
    (ρ : Ordinary.Twisted.Act D M) (σ : Ordinary.Twisted.Act D N)
    (τ : Ordinary.Twisted.Act D P) (b : M →+ N →+ P) :
    Ordinary.Twisted.Products p ρ σ τ b := by
  exact Ordinary.Twisted.products p hp ρ σ τ b

end ProfiniteFibres
