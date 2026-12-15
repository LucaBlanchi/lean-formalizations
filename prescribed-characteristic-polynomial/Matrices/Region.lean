module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


namespace Matrices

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

@[simp] theorem mem_family {b : Body} {T : ℝ} {P : Mat n → Prop} {A : Mat n} :
    A ∈ family b T P ↔ InRegion b T A ∧ P A :=
  Set.Finite.mem_toFinset _

end Matrices
