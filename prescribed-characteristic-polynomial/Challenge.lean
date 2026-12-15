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

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Divisors
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.FieldTheory.Separable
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

open Polynomial Module LinearMap Submodule


variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Realise the quotient of successive kernels inside the first kernel.
The index is zero based. -/
def columnLayer (F : Module.End K V) (j : ℕ) :=
  (ker (F^(j+1))).map (F^j)

def primaryColumn (A : Module.End K V) (p : K[X]) (j : ℕ) :=
  finrank K (columnLayer (aeval A p) j) / p.natDegree

abbrev IntSquare (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def IntEntryBound {n : ℕ} (T : ℝ) (A : IntSquare n) : Prop :=
  ∀ i j, |(A i j : ℝ)| ≤ T

def intInterval (R : ℝ) : Finset ℤ := Finset.Icc (-⌊R⌋) ⌊R⌋

@[simp] theorem mem_intInterval {R : ℝ} {a : ℤ} :
    a ∈ intInterval R ↔ |(a : ℝ)| ≤ R := by
  rw [intInterval, Finset.mem_Icc, abs_le, _root_.neg_le, Int.le_floor, Int.cast_neg,
    Int.le_floor, _root_.neg_le]

theorem intEntryBound_finite (n : ℕ) (R : ℝ) :
    {A : IntSquare n | IntEntryBound R A}.Finite := by
  have hr : (Set.univ.pi (fun _ : Fin n => (intInterval R : Set ℤ))).Finite :=
    Set.Finite.pi fun _ => Finset.finite_toSet _
  have hm := Set.Finite.pi (fun _ : Fin n => hr)
  refine (hm.image Matrix.of).subset ?_
  exact fun A h => ⟨fun i j => A i j,fun i _ j _ => mem_intInterval.mpr (h i j), rfl⟩

namespace Prescribed

variable {n r : ℕ}

/-- Distinct monic factors over ℚ, each supplied with an integral lift. -/
structure Factors (n r : ℕ) where
  p : Fin r → ℚ[X]
  e : Fin r → ℕ
  monic : ∀ i,(p i).Monic
  integral : ∀ i, ∃ f : ℤ[X], f.Monic ∧ f.map (Int.castRingHom ℚ) = p i
  irred : ∀ i,Irreducible (p i)
  coprime : Pairwise fun i j => IsCoprime (p i) (p j)
  pos : ∀ i, 0 < e i
  degree : ∑ i,(p i).natDegree * e i = n

def Factors.poly (F : Factors n r) := ∏ i,(F.p i)^(F.e i)

/-- The relative additive index of the monogenic order in the integral closure. -/
def orderIndex (p : ℚ[X]) : ℕ :=
  (Algebra.adjoin ℤ ({AdjoinRoot.root p} : Set (AdjoinRoot p))).toSubmodule.toAddSubgroup.relIndex
    (integralClosure ℤ (AdjoinRoot p)).toSubmodule.toAddSubgroup

abbrev Columns (n r : ℕ) := Fin r → Fin n → ℕ

def Factors.profile (F : Factors n r) (A : Mat n) : Columns n r :=
  fun i j => primaryColumn A.toLin' (F.p i) j.val

def count (n : ℕ) (f : ℚ[X]) (T : ℝ) :=
  (family .box T (fun A : Mat n => A.charpoly = f)).card

def typeCount (F : Factors n r) (w : Columns n r) (T : ℝ) :=
  (family .box T (fun A : Mat n => A.charpoly = F.poly ∧ F.profile A = w)).card

def centralizerDegree (F : Factors n r) (w : Columns n r) :=
  ∑ i, ∑ j,(F.p i).natDegree * (w i j)^2

def exponent (F : Factors n r) (w : Columns n r) :=
  (n^2 - centralizerDegree F w)/2

def boxWith (n : ℕ) (T : ℝ) (P : IntSquare n → Prop) : Finset (IntSquare n) :=
  ((intEntryBound_finite n T).subset
    (show {A : IntSquare n | IntEntryBound T A ∧ P A} ⊆ _ from fun _ h => h.1)).toFinset

def repeated {n : ℕ} (A : IntSquare n) : Prop :=
  ¬ (A.map (Int.castRingHom ℂ)).charpoly.Separable

def notDiagonalizable {n : ℕ} (A : IntSquare n) : Prop :=
  (⨆ μ : ℂ, Module.End.eigenspace (A.map (Int.castRingHom ℂ)).toLin' μ) ≠ ⊤

def RationalConjugate (A B : Mat n) :=
  ∃ e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ),e.conj A.toLin' = B.toLin'
def classCount (A : Mat n) (T : ℝ) := (family .box T (RationalConjugate A)).card

end Prescribed
end
end Matrices

namespace PrescribedCounting
open Matrices Matrices.Prescribed Polynomial Filter

theorem uniform (n : ℕ) :
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ f : ℤ[X], f.Monic → f.natDegree = n →
    ∀ {T : ℝ}, 2 ≤ T → (count n (f.map (Int.castRingHom ℚ)) T : ℝ) ≤
      C * T^((n:ℝ)*(n-1)/2+ε) :=
  by sorry

theorem columns (n : ℕ) :
  ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ {r : ℕ} (F : Factors n r) (w : Columns n r)
    {T : ℝ}, 2 ≤ T → (typeCount F w T : ℝ) ≤
      C * T^(exponent F w) * Real.log (2*T)^b *
        ∏ i, (((orderIndex (F.p i)).divisors.card : ℝ)^b) :=
  by sorry

theorem multiplicities {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      T^((n:ℝ)^2-2*n+2-ε) ≤ ((boxWith n T notDiagonalizable).card:ℝ) ∧
      (boxWith n T notDiagonalizable).card ≤ (boxWith n T repeated).card ∧
      ((boxWith n T repeated).card:ℝ) ≤ T^((n:ℝ)^2-2*n+2+ε) :=
  by sorry

theorem conjugacy (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} (F : Factors n r) (A : Mat n),
      A.charpoly = F.poly → ∀ {T : ℝ}, 2 ≤ T →
        (classCount A T : ℝ) ≤ C * T^((exponent F (F.profile A) : ℝ) + ε) :=
  by sorry

end PrescribedCounting
