module

public import Matrices.Region
public import Matrices.Noncyclic
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section


namespace Matrices
open Polynomial Matrix
noncomputable section

def reducibleCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬ Irreducible A.charpoly)).card

def eigenvalueCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ))).card

def defectCount (n m : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat (n+1) => PrimaryDefect m A)).card

def splitCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => CoprimeSplit A.charpoly)).card

def shifts (T : ℝ) : Finset ℚ :=
  (Finset.Icc 1 ⌊T⌋).image (fun t : ℤ => (t : ℚ))

theorem shifts_card (T : ℝ) : (shifts T).card = ⌊T⌋.toNat := by
  rw [shifts, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc,
      add_sub_cancel_right]

theorem shifts_spec {t : ℚ} {T : ℝ} (h : t ∈ shifts T) :
    t ≠ 0 ∧ ∃ z : ℤ, t = z ∧ |(z : ℝ)| ≤ T := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hp, ht⟩ := Finset.mem_Icc.mp hz
  have pos : 0 < z := hp
  refine ⟨Int.cast_ne_zero.mpr pos.ne', z, rfl, ?_⟩
  rw [abs_of_pos (Int.cast_pos.mpr pos)]
  exact Int.le_floor.mp ht
end
end Matrices
