module

public import Matrices.BinaryCusp

@[expose] public section


namespace Matrices
open Real Submodule
noncomputable section
abbrev PlanePair (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def binaryRegion (n : ℕ) (X : ℝ) : Set (PlanePair n) :=
  {p | p.1 ∈ euclideanIntegerLattice n ∧ p.2 ∈ euclideanIntegerLattice n ∧
    BinaryReduced p.1 p.2 ∧ binaryArea p.1 p.2 ≤ X}

theorem binaryRegion_finite (n : ℕ) (X : ℝ) : (binaryRegion n X).Finite := by
  have hb := finite_lattice_ball (euclideanIntegerLattice n) (2*X)
  apply (hb.prod hb).subset
  rintro ⟨u,v⟩ ⟨hu,hv,hr,ha⟩
  have h := (hr.norm_bounds zero_lt_one (euclidean_integer_minimum hu hr.nz) ha).2
  rw [div_one] at h
  exact ⟨⟨hu,hr.length.trans h⟩,⟨hv,h⟩⟩

def binaryPairs (n : ℕ) (X : ℝ) : Finset (PlanePair n) := (binaryRegion_finite n X).toFinset

@[simp] theorem mem_binaryPairs {p : PlanePair n} {X : ℝ} :
    p ∈ binaryPairs n X ↔ p.1 ∈ euclideanIntegerLattice n ∧ p.2 ∈ euclideanIntegerLattice n ∧
      BinaryReduced p.1 p.2 ∧ binaryArea p.1 p.2 ≤ X :=
  Set.Finite.mem_toFinset _

def cuspPairs (n : ℕ) (X Y : ℝ) : Finset (PlanePair n) :=
  (binaryPairs n X).filter (fun p => Y*‖p.1‖^2 ≤ binaryArea p.1 p.2)

variable [NeZero n]

theorem cuspPairs_card {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) :
    ((cuspPairs n X Y).card : ℝ) ≤ binaryCost n * X^n / Y := by
  apply binary_cusp_card _ hX hY
  intro p hp
  obtain ⟨hp,hy⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_binaryPairs.mp hp
  exact ⟨h₁,h₂,h₃,h₄,hy⟩

theorem binaryPairs_card {X : ℝ} (hX : 0 ≤ X) :
    ((binaryPairs n X).card : ℝ) ≤ 2 * binaryCost n * X^n := by
  have hh : ((binaryPairs n X).card : ℝ) ≤ binaryCost n * X^n / (1/2) := by
    apply binary_cusp_card _ hX (by norm_num)
    intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_binaryPairs.mp hp
    refine ⟨h₁,h₂,h₃,h₄,?_⟩
    linarith [h₃.prod_le,mul_le_mul_of_nonneg_left h₃.length (norm_nonneg p.1)]
  linarith

theorem binary_cusp_weight {X Y M : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) (hM : 0 ≤ M)
    (w : PlanePair n → ℝ) (hw : ∀ p ∈ cuspPairs n X Y, |w p| ≤ M) :
    |∑ p ∈ cuspPairs n X Y, w p| ≤ binaryCost n * X^n / Y * M := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum hw).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cuspPairs_card hX hY) hM

end
end Matrices
