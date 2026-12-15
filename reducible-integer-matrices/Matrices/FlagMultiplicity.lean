module

public import Matrices.FlagCountFin
public import Matrices.FrobReindex

@[expose] public section


namespace Matrices
open Matrix
open scoped ENNReal
noncomputable section

variable {r : ℕ} (m : Fin r → ℕ)

abbrev OrderedSquare (K : Type*) := Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) K

def orderedBlocks {K : Type*} (A : OrderedSquare m K) : BlockMat m K :=
  unpackBlock (m := m) (A.submatrix (orderedBlockIndex m) (orderedBlockIndex m))

def flagBlockData (A : OrderedSquare m ℤ) :
    FlagDiagonal m ℤ × (∀ a, UpperEntries m ℤ a) :=
  (fun i => orderedBlocks m A i i, fun p => orderedBlocks m A p.val.1 p.val.2)

def validFlagData (A : OrderedSquare m ℤ) : Prop :=
  (∀ i j, j < i → orderedBlocks m A i j = 0) ∧ flagCoprime (flagBlockData m A).1

theorem flagBlockData_recover {A : OrderedSquare m ℤ} (ha : validFlagData m A) :
    flagEntries m (flagBlockData m A).1 (flagBlockData m A).2 =
      (A.map (Int.cast : ℤ → ℝ)).submatrix (orderedBlockIndex m) (orderedBlockIndex m) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  let B := fun i => ((flagBlockData m A).1 i).map (Int.cast : ℤ → ℝ)
  let x : FlagVariables m := fun p => (0,(flagBlockData m A).2 p)
  change blockEntries B x i j a b = ((orderedBlocks m A i j a b) : ℝ)
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [blockEntries_upper _ _ _ _ hij]
    rfl
  · rw [blockEntries_diag]
    rfl
  · rw [blockEntries_zero _ _ _ _ hij,ha.1 i j hij]
    simp

theorem flagCountFin_card_le {I : Type*} [Fintype I] (h : OrderedSquare m ℝ)
    (M : I → OrderedSquare m ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L)
    (hv : ∀ i, validFlagData m (M i)) : (Fintype.card I : ℝ≥0∞) ≤ flagCountFin m L h := by
  classical
  let e := orderedBlockIndex m
  let H := h.submatrix e e
  let encode := fun i => flagBlockData m (M i)
  have he : Function.Injective encode := by
    intro i j hij
    have eq := congrArg (fun p => flagEntries m p.1 p.2) hij
    rw [show encode i = flagBlockData m (M i) from rfl, show encode j = flagBlockData m (M j) from rfl,
      flagBlockData_recover m (hv i), flagBlockData_recover m (hv j)] at eq
    apply hi
    ext a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact Int.cast_injective (α := ℝ) (Matrix.ext_iff.mpr eq a b)
  let weight := fun p : FlagDiagonal m ℤ × (∀ a, UpperEntries m ℤ a) =>
    if flagCoprime p.1 then frobIndicator L (H * flagEntries m p.1 p.2 * H⁻¹) else 0
  have hw (i : I) : 1 ≤ weight (encode i) := by
    simp only [weight,encode,ite_eq_left (hv i).2,flagBlockData_recover m (hv i)]
    apply le_of_eq
    symm
    apply Set.indicator_of_mem
    change frob (h.submatrix e e * ((M i).map Int.cast).submatrix e e * (h.submatrix e e)⁻¹) ≤ L
    rw [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv, frob_submatrix_equiv]
    exact hf i
  calc
    _ = ∑' _i : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' i, weight (encode i) := ENNReal.tsum_le_tsum hw
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective he weight
    _ = flagCountFin m L h := by
      rw [ENNReal.tsum_prod', flagCountFin]
      apply tsum_congr
      intro B
      by_cases hp : flagCoprime B
      · simp only [weight, flagTermFin, hp, ite_true]
        rfl
      · simp only [weight, flagTermFin, hp, ite_false, tsum_zero]

end
end Matrices
