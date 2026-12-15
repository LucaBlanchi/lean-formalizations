module

public import Matrices.AlternatingSeedRank

@[expose] public section

namespace Matrices
open Matrix
noncomputable section
variable {b : ℕ}

def altSeedLoss : ℝ := 1 + 2 * alternatingLoss 6 4

theorem altSeedLoss_ge : 1 ≤ altSeedLoss := by
  unfold altSeedLoss
  linarith [alternatingLoss_nonneg 6 4]

def altSeedBudget (b : ℕ) := alternatingShell (altSeedLoss * b)

theorem altSeedLift_exists (u : AltSeed b) :
    ∃ C : IntSquare 4, (altSeedSpace u).basis.B * C = altSeedMatrix u ∧
      ∀ i j, |(C i j : ℝ)| * (altSeedSpace u).basis.L i ≤ altSeedLoss * b := by
  have hm (j) : castRatVec (Fin 6) ((altSeedMatrix u).col j) ∈ (altSeedSpace u).val := by
    rw [altSeedSpace_eq]
    exact Submodule.subset_span (Set.mem_range_self (f := ((altSeedMatrix u).map
      (Int.castRingHom ℚ)).col) j)
  choose c hc hb using fun j => (altSeedSpace u).basis.lift ((altSeedMatrix u).col j) (hm j)
  refine ⟨(Matrix.of c)ᵀ,?_,?_⟩
  · ext i j
    exact congrFun (hc j) i
  · intro i j
    refine (hb j (2*b) (by positivity) (fun k => altSeedMatrix_bound u k j) i).trans ?_
    unfold altSeedLoss
    linarith [Nat.cast_nonneg (α := ℝ) b]

def altSeedLift (u : AltSeed b) := Classical.choose (altSeedLift_exists u)

theorem altSeedLift_eq (u : AltSeed b) :
    (altSeedSpace u).basis.B * altSeedLift u = altSeedMatrix u :=
  (Classical.choose_spec (altSeedLift_exists u)).1

theorem altSeedLift_det (u : AltSeed b) : (altSeedLift u).det ≠ 0 := by
  have he : (altSeedMatrix u).submatrix altTop id =
      (altSeedSpace u).basis.B.submatrix altTop id * altSeedLift u := by
    rw [← altSeedLift_eq u]
    ext i j
    simp [Matrix.mul_apply]
  have hh := altSeedMatrix_minor u
  rw [he,det_mul] at hh
  exact right_ne_zero_of_mul hh

theorem altSeedLift_bound (u : AltSeed b) (i j) :
    |(altSeedLift u i j : ℝ)| * 2^(altSeedSpace u).shell i ≤ altSeedLoss * b := by
  refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans
    ((Classical.choose_spec (altSeedLift_exists u)).2 i j)
  exact alternatingShell_le ((altSeedSpace u).basis.low i)

theorem altSeedShell_le (u : AltSeed b) (i) : (altSeedSpace u).shell i ≤ altSeedBudget b := by
  apply alternatingShell_ge
  have hn : ∃ j, altSeedLift u i j ≠ 0 := by
    by_contra! h
    exact altSeedLift_det u (Matrix.det_eq_zero_of_row_eq_zero i h)
  obtain ⟨j,hj⟩ := hn
  have h : 1 ≤ |(altSeedLift u i j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact (le_mul_of_one_le_left (by positivity) h).trans (altSeedLift_bound u i j)

theorem altSeedLift_box (u : AltSeed b) (i j) :
    |(altSeedLift u i j : ℝ)| ≤ 2*(2:ℝ)^(altSeedBudget b - (altSeedSpace u).shell i) := by
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^(altSeedSpace u).shell i by positivity)
  rw [mul_assoc, ← pow_add,Nat.sub_add_cancel (altSeedShell_le u i)]
  exact (altSeedLift_bound u i j).trans (alternatingShell_lt _).le

end
end Matrices
