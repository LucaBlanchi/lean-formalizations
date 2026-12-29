module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DenseSpectrum

open groupCohomology Set

noncomputable section

def Cocycle {G V : Type*} [Group G] [AddCommGroup V] (f : G → G → V) : Prop :=
  ∀ x y z, f x y + f (x*y) z = f x (y*z) + f y z

def δ {G V : Type*} [Group G] [AddCommGroup V] (u : G → V) (x y : G) :=
  u x + u y - u (x*y)

section
variable {G : Type*} [Group G]
def FiniteColumns (f : G → G → ℝ) : Prop :=
  ∀ y, (range fun x => f x y).Finite


def weakIntegral (G : Type*) [Group G] : Set (G → G → ℝ) :=
  {f | ∃ b : G → G → ℤ, Cocycle b ∧ (∀ y, ∃ M : ℤ, ∀ x, |b x y| ≤ M) ∧
     ∀ x y, f x y = (b x y : ℝ)}

end

abbrev trivialReal (G : Type) [Group G] := Rep.trivial ℝ G ℝ

variable {G : Type} [Group G]

def cochain (c : cocycles₂ (trivialReal G)) : G → G → ℝ := fun a b => c (a,b)

def columnSpace (G : Type) [Group G] : Submodule ℝ (H2 (trivialReal G)) where
  carrier := {z | ∃ c : cocycles₂ (trivialReal G), H2π _ c = z ∧ FiniteColumns (cochain c)}
  zero_mem' := by
    refine ⟨0,map_zero _,?_⟩
    intro y
    exact (Set.finite_singleton (0:ℝ)).subset (Set.range_subset_iff.mpr (fun _ => rfl))
  add_mem' := by
    rintro z w ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    refine ⟨a+b,map_add _ _ _,fun y => ?_⟩
    refine (((ha y).prod (hb y)).image (fun p => p.1 + p.2)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(cochain a x y, cochain b x y),⟨Set.mem_range_self x,Set.mem_range_self x⟩,rfl⟩
  smul_mem' := by
    rintro r z ⟨a,rfl,ha⟩
    refine ⟨r • a,map_smul _ _ _,fun y => ?_⟩
    refine ((ha y).image (fun z => r • z)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨cochain a x y,Set.mem_range_self x,rfl⟩

def integralClasses (G : Type) [Group G] : Set (H2 (trivialReal G)) :=
  {z | ∃ c : cocycles₂ (trivialReal G), H2π _ c = z ∧ cochain c ∈ weakIntegral G}

def weakClass (G : Type) [Group G] : Set (H2 (trivialReal G)) :=
  {z | ∃ c : cocycles₂ (trivialReal G), H2π _ c = z ∧ ∀ y, ∃ M : ℝ, ∀ x, |cochain c x y| ≤ M}

def integralClass (G : Type) [Group G] : Set (H2 (trivialReal G)) :=
  {z | ∃ c : cocycles₂ (trivialReal G), H2π _ c = z ∧
         ∃ f : G → G → ℤ, ∀ x y, cochain c x y = (f x y : ℝ)}

def NoTorsion (G : Type) [Group G] := ∀ g : G, ∀ n : ℕ, n ≠ 0 → g^n = 1 → g = 1

/-- Theorem 3, second assertion. The cohomology class of a bounded real cocycle lies outside the span of weakly bounded integral classes. -/
theorem bounded_class :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧
      ∃ c : cocycles₂ (trivialReal G), (∃ M : ℝ, ∀ g h, |cochain c g h| ≤ M) ∧
      H2π _ c ∉ Submodule.span ℝ (weakClass G ∩ integralClass G) :=
  by sorry

/-- A two-generated, torsion-free residually finite example with continuum many independent classes in the quotient. -/
theorem two_generated_family :
    ∃ (G : Type) (_ : Group G), (∃ x y : G, Subgroup.closure ({x,y} : Set G) = ⊤) ∧
      Group.ResiduallyFinite G ∧ NoTorsion G ∧
      ∃ c : (ℕ → Bool) → cocycles₂ (trivialReal G),
        (∀ x g h, |cochain (c x) g h| ≤ 234) ∧
        LinearIndependent ℝ (fun x =>
          (Submodule.span ℝ (weakClass G ∩ integralClass G)).mkQ (H2π _ (c x))) :=
  by sorry

/-- Separate weak boundedness and integrality can be witnessed by a single cocycle. -/
theorem integrality (G : Type) [Group G] :
    integralClasses G = weakClass G ∩ integralClass G :=
  by sorry

/-- For finitely generated groups the span is exactly the subspace admitting finite columns. -/
theorem columns_eq_span (G : Type) [Group G] [Group.FG G] :
    columnSpace G = Submodule.span ℝ (integralClasses G) :=
  by sorry

/-- All values of a real two-cocycle with finite columns lie in one finitely generated additive subgroup. -/
theorem fg_range [Group.FG G] {f : G → G → ℝ} (hf : Cocycle f) (h : FiniteColumns f) :
    ∃ V : Submodule ℤ ℝ, Module.Finite ℤ V ∧ ∀ x y, f x y ∈ V :=
  by sorry

/-- An elementary inhomogeneous cochain version independent of the choice of a model for cohomology. -/
theorem raw_example :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ ∃ c : G → G → ℝ, Cocycle c ∧
      (∀ g h, |c g h| ≤ 234) ∧
      (∀ u : G → ℝ, ¬ FiniteColumns (c - δ u)) ∧
      ∀ u : G → ℝ, c - δ u ∉ Submodule.span ℝ (weakIntegral G) :=
  by sorry

end
end DenseSpectrum
