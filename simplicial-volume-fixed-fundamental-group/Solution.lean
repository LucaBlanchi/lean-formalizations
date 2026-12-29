module

public import Proofs

@[expose] public section

namespace DenseSpectrum

open groupCohomology Set

noncomputable section

variable {G : Type} [Group G]

/-- Theorem 3, second assertion. The cohomology class of a bounded real cocycle lies outside the span of weakly bounded integral classes. -/
theorem bounded_class :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧
      ∃ c : cocycles₂ (trivialReal G), (∃ M : ℝ, ∀ g h, |cochain c g h| ≤ M) ∧
      H2π _ c ∉ Submodule.span ℝ (weakClass G ∩ integralClass G) :=
  paper_statement

/-- A two-generated, torsion-free residually finite example with continuum many independent classes in the quotient. -/
theorem two_generated_family :
    ∃ (G : Type) (_ : Group G), (∃ x y : G, Subgroup.closure ({x,y} : Set G) = ⊤) ∧
      Group.ResiduallyFinite G ∧ NoTorsion G ∧
      ∃ c : (ℕ → Bool) → cocycles₂ (trivialReal G),
        (∀ x g h, |cochain (c x) g h| ≤ 234) ∧
        LinearIndependent ℝ (fun x =>
          (Submodule.span ℝ (weakClass G ∩ integralClass G)).mkQ (H2π _ (c x))) :=
  strong

/-- Separate weak boundedness and integrality can be witnessed by a single cocycle. -/
theorem integrality (G : Type) [Group G] :
    integralClasses G = weakClass G ∩ integralClass G :=
  rounding G

/-- For finitely generated groups the span is exactly the subspace admitting finite columns. -/
theorem columns_eq_span (G : Type) [Group G] [Group.FG G] :
    columnSpace G = Submodule.span ℝ (integralClasses G) :=
  span_characterization G

/-- All values of a real two-cocycle with finite columns lie in one finitely generated additive subgroup. -/
theorem fg_range [Group.FG G] {f : G → G → ℝ} (hf : Cocycle f) (h : FiniteColumns f) :
    ∃ V : Submodule ℤ ℝ, Module.Finite ℤ V ∧ ∀ x y, f x y ∈ V :=
  finite_lattice hf h

/-- An elementary inhomogeneous cochain version independent of the choice of a model for cohomology. -/
theorem raw_example :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ ∃ c : G → G → ℝ, Cocycle c ∧
      (∀ g h, |c g h| ≤ 234) ∧
      (∀ u : G → ℝ, ¬ FiniteColumns (c - δ u)) ∧
      ∀ u : G → ℝ, c - δ u ∉ Submodule.span ℝ (weakIntegral G) :=
  answer

end
end DenseSpectrum
