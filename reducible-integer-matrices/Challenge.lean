module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section

/-! Integral matrices in two regions, with factorizations over the rationals.
Every count is a count of matrices, even when factors have equal degrees. -/
namespace Matrices
open Polynomial NumberField
noncomputable section

inductive Body
  | box
  | ball

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

variable {n : ℕ}

/-- Rational coordinates allow direct use of factorization over ℚ.
The entry condition enforces integrality in both regions. -/
def InRegion (b : Body) (T : ℝ) (A : Mat n) : Prop :=
  (∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧
  (b = .ball → ∑ i, ∑ j, (A i j : ℝ)^2 ≤ T^2)

theorem region_finite (b : Body) (T : ℝ) :
    {A : Mat n | InRegion b T A}.Finite := by
  let s := (fun z : ℤ => (z : ℚ)) '' Set.Icc (-⌊T⌋) ⌊T⌋
  have hs : s.Finite := (Set.finite_Icc _ _).image _
  have rows : (Set.univ.pi fun _ : Fin n => s).Finite := Set.Finite.pi fun _ => hs
  have mats := Set.Finite.pi (fun _ : Fin n => rows)
  refine (mats.image Matrix.of).subset ?_
  intro A h
  refine ⟨fun i j => A i j, ?_, rfl⟩
  intro i _ j _
  obtain ⟨z,hz,bz⟩ := h.1 i j
  refine ⟨z, ⟨?_, Int.le_floor.mpr (le_trans (le_abs_self _) bz)⟩, hz.symm⟩
  rw [neg_le, Int.le_floor, Int.cast_neg]
  exact (neg_le_abs _).trans bz

noncomputable def family (b : Body) (T : ℝ) (P : Mat n → Prop) : Finset (Mat n) :=
  ((region_finite b T).subset
    (show {A : Mat n | InRegion b T A ∧ P A} ⊆ _ from fun _ h => h.1)).toFinset

def reducibleCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬ Irreducible A.charpoly)).card

def eigenvalueCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ))).card

def HasPattern {r : ℕ} (k : Fin r → ℕ) (p : ℚ[X]) (irr : Bool) : Prop :=
  ∃ f : Fin r → ℚ[X], (∀ i, (f i).Monic ∧ (f i).natDegree = k i ∧
    (irr = true → Irreducible (f i))) ∧
    Pairwise (fun i j => IsCoprime (f i) (f j)) ∧ p = ∏ i, f i

noncomputable def patternCount (n : ℕ) {r : ℕ} (k : Fin r → ℕ)
    (b : Body) (T : ℝ) (irr : Bool) : ℕ :=
  (family b T (fun A : Mat n => HasPattern k A.charpoly irr)).card

def crossDegree {r : ℕ} (k : Fin r → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j then k i * k j else 0

def irreduciblePowerCount (n k m : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ∃ f : ℚ[X], f.Monic ∧ Irreducible f ∧
    f.natDegree=k ∧ A.charpoly=f^m)).card

/-! The Galois action uses a single splitting field for all factors. -/
section
variable {I K : Type*} [Field K] [NumberField K] {k : I → ℕ}

/-- A labeling of all roots, with no repetitions even across different factors. -/
def DistinctRoots (f : I → ℤ[X]) (a : ∀ i, Fin (k i) → K) : Prop :=
  Function.Injective (fun x : Σ i, Fin (k i) => a x.1 x.2) ∧
  ∀ i j, aeval (a i j) (f i) = 0

/-- Permutations realized on a fixed labeling of the roots. -/
def rootAction (a : ∀ i, Fin (k i) → K) : Subgroup (∀ i, Equiv.Perm (Fin (k i))) where
  carrier := {σ | ∃ g : Gal(K/ℚ), ∀ i j, g (a i j) = a i (σ i j)}
  one_mem' := ⟨1,fun _ _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨g*h,fun i j => (congrArg g (hh i j)).trans (hg i _)⟩
  inv_mem' := by
    rintro σ ⟨g,hg⟩
    refine ⟨g⁻¹, fun i j => ?_⟩
    apply g.injective
    simp [hg]

variable [Fintype I]

abbrev jointField (f : I → ℤ[X]) := ((∏ i, f i).map (algebraMap ℤ ℚ)).SplittingField

instance jointField_numberField (f : I → ℤ[X]) : NumberField (jointField f) where

instance jointField_galois (f : I → ℤ[X]) : IsGalois ℚ (jointField f) where

/-- The product is squarefree and the induced action in its splitting field
is the full direct product of the symmetric groups of the blocks. -/
def FullJointGalois (k : I → ℕ) (f : I → ℤ[X]) : Prop :=
  ∃ a : ∀ i, Fin (k i) → jointField f, DistinctRoots f a ∧ rootAction a = ⊤

end

variable {r : ℕ}

def RationalFullGalois (m : Fin r → ℕ) (f : Fin r → ℚ[X]) : Prop :=
  ∃ g : Fin r → ℤ[X], (∀ i, (g i).map (Int.castRingHom ℚ) = f i) ∧ FullJointGalois m g

def HasBadPattern (m : Fin r → ℕ) (p : ℚ[X]) : Prop :=
  ∃ f : Fin r → ℚ[X], (∀ i, (f i).Monic ∧ (f i).natDegree = m i) ∧
    Pairwise (fun i j => IsCoprime (f i) (f j)) ∧ p = ∏ i, f i ∧ ¬ RationalFullGalois m f

/-- Count a matrix only if all its coprime factorizations of these degrees
are squarefree and have the full product Galois action. -/
def goodPatternCount (n : ℕ) {r : ℕ} (k : Fin r → ℕ)
    (b : Body) (T : ℝ) (irr : Bool) : ℕ :=
  (family b T (fun A : Mat n => HasPattern k A.charpoly irr ∧
    ¬ HasBadPattern k A.charpoly)).card

def LineFactorization (n : ℕ) (p : ℚ[X]) : Prop :=
  ∃ f : Fin 2 → ℚ[X], (f 0).Monic ∧ (f 0).natDegree = 1 ∧
    (f 1).Monic ∧ (f 1).natDegree = n-1 ∧ Irreducible (f 1) ∧ p = f 0 * f 1 ∧
    RationalFullGalois ![1,n-1] f

def exceptionalLineCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬Irreducible A.charpoly ∧
    ¬LineFactorization n A.charpoly)).card

abbrev RatSpace (n : ℕ) := Submodule ℚ (Fin n → ℚ)

open Module
def RationalEigenline (A : Mat n) (W : RatSpace n) : Prop :=
  finrank ℚ W = 1 ∧ W.map A.toLin' ≤ W

def uniqueLineCount (n : ℕ) (b : Body) (T : ℝ) :=
  (family b T (fun A : Mat n => ¬Irreducible A.charpoly ∧ ∃! W, RationalEigenline A W)).card

open MeasureTheory Metric
def planeBall (n : ℕ) := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The natural action on n distinct roots of the given monic integral polynomial. -/
def FullSymmetric (n : ℕ) (f : ℚ[X]) : Prop :=
  RationalFullGalois (fun _ : Fin 1 => n) (fun _ => f)

/-- Section 8, including reducible characteristic polynomials. -/
def exceptionalCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬FullSymmetric n A.charpoly)).card

end
end Matrices

namespace MatrixCounting
open Matrices Filter Real
open scoped Topology

/-- Theorem 1. Leading term, error and exceptions to the linear factor with symmetric complement. -/
theorem reducible {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ∃ c : ℝ, 0 < c ∧
      (b = .ball → c = n * ((n:ℝ)-1) * planeBall n * planeBall (n^2-n+1) /
        (2 * (riemannZeta n).re)) ∧
      ((fun T => (reducibleCount n b T : ℝ) - c * T^(n^2-n+1) * log T)
        =O[atTop] (fun T : ℝ => T^(n^2-n+1))) ∧
      ((fun T => (exceptionalLineCount n b T : ℝ))
        =O[atTop] (fun T : ℝ => T^(n^2-n+1))) :=
  by sorry

/-- Theorem 1. Removing matrices with an integer eigenvalue. -/
theorem without_integer_root {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun T => ((reducibleCount n b T : ℝ) - eigenvalueCount n b T) /
        (T^(n^2-2*n+4) * log T)) atTop (𝓝 c) ∧
      Tendsto (fun T => (goodPatternCount n ![2,n-2] b T true : ℝ) /
        ((reducibleCount n b T : ℝ) - eigenvalueCount n b T)) atTop (𝓝 1) :=
  by sorry

/-- Theorem 2. Both factorization conventions and the full product Galois action. -/
theorem factor_degrees {n r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hs : (∑ i, k i) = n) (b : Body) :
    ∀ irr : Bool,
      ((fun T => (patternCount n k b T irr : ℝ))
        =Θ[atTop] (fun T : ℝ => T^(n^2-crossDegree k)*(log T)^(r-1))) ∧
      Tendsto (fun T => (goodPatternCount n k b T irr : ℝ) / patternCount n k b T irr)
        atTop (𝓝 1) :=
  by sorry

/-- Lemma 4. Powers of a single irreducible. -/
theorem pure_powers {n k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hn : n = k*m) (b : Body) :
    (fun T => (irreduciblePowerCount n k m b T : ℝ)) =O[atTop]
      (fun T : ℝ => T^(n^2-2*n+3)*log T) :=
  by sorry

/-- Theorem 6. The Frobenius ball constant for characteristic polynomials factoring over ℚ into two distinct monic irreducibles of degrees 2 and n−2. -/
theorem quadratic_ball {l : ℕ} (hl : 2 ≤ l) :
    let n := 2+l
    Tendsto (fun T => (patternCount n ![2,l] .ball T true : ℝ) /
      (T^(n^2-2*l) * log T)) atTop
      (𝓝 (2 * (n:ℝ) * l * (1 / (n:ℝ) * n.choose 2 *
        (planeBall (n-1) * planeBall n * (riemannZeta 2).re /
          (planeBall 1 * planeBall 2 * (riemannZeta ↑(n-1)).re * (riemannZeta n).re))) *
        planeBall (n^2-2*l) / (if l = 2 then (2:ℝ) else 1))) :=
  by sorry

/-- Section 7. A typical reducible matrix has exactly one rational eigenline. -/
theorem unique_line {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    Tendsto (fun T => (uniqueLineCount n b T : ℝ) / reducibleCount n b T)
      atTop (𝓝 1) :=
  by sorry

theorem exceptional {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ∃ c : ℝ, 0 < c ∧
      ((fun T => (reducibleCount n b T : ℝ) - c * T^(n^2-n+1) * log T)
        =O[atTop] (fun T : ℝ => T^(n^2-n+1))) ∧
      ((fun T => (exceptionalCount n b T : ℝ) - c * T^(n^2-n+1) * log T)
        =O[atTop] (fun T : ℝ => T^(n^2-n+1))) :=
  by sorry

theorem quartic (b : Body) :
    (fun T => (exceptionalCount 4 b T : ℝ) - reducibleCount 4 b T)
      =Θ[atTop] (fun T : ℝ => T^13) :=
  by sorry

theorem cubic (b : Body) (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount 3 b T : ℝ) - reducibleCount 3 b T)
      =O[atTop] (fun T : ℝ => T^(6+ε)) :=
  by sorry

theorem higher {n : ℕ} (hn : 5 ≤ n) (b : Body) (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount n b T : ℝ) - reducibleCount n b T)
      =O[atTop] (fun T : ℝ => T^(((n^2-n+1:ℕ):ℝ)-1/2+ε)) :=
  by sorry

end MatrixCounting
