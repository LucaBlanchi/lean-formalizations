module

public import Proofs.Statement
public import Proofs.Regular
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace LampKernel

open Classical
open scoped ComplexInnerProductSpace

variable {G : Type} [Group G] {I : Type} [Fintype I]

def diagonal (d : I → Word) (i j : I) := if i = j then d i else 0

theorem diagonal_kernel (d : I → Word) (φ : FreeGroup (Fin 3) →* G)
    (u : I → Space G) :
    InMatrixKernel (diagonal d) φ u ↔ ∀ i, InKernel (d i) φ (u i) := by
  have e (i : I) (h : G) :
      (∑ j, (diagonal d i j).sum (fun g z => (z : ℂ) * u j ((φ g)⁻¹ * h))) =
        (d i).sum (fun g z => (z : ℂ) * u i ((φ g)⁻¹ * h)) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [diagonal]
    · intro j _ hj
      simp [diagonal, Ne.symm hj]
  simp only [InMatrixKernel, e, InKernel]

theorem diagonal_dimension (d : I → Word) (φ : FreeGroup (Fin 3) →* G)
    (x : I → ℝ) (h : ∀ i, HasDimension (d i) φ (x i)) :
    HasMatrixDimension (diagonal d) φ (∑ i, x i) := by
  unfold HasDimension at h
  choose v hv hp hx using h
  refine ⟨fun i j => if i = j then v i else 0, ?_, ?_, ?_⟩
  · intro i
    rw [diagonal_kernel]
    intro j
    by_cases h : i = j
    · subst j; simpa using hv i
    · simp [h, InKernel]
  · intro i w hw
    rw [diagonal_kernel] at hw
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [ite_true]; exact hp i _ (hw i)
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hx]

theorem zero_dimension (φ : FreeGroup (Fin 3) →* G) : HasDimension 0 φ 1 := by
  refine ⟨delta 1, ?_, fun _ _ => rfl, ?_⟩
  · simp [InKernel]
  · simp [delta_apply]

theorem matrix_from_scalar (T : Word)
    (h : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1/8) →
      ∃ (G : Type) (_ : Group G) (φ : FreeGroup (Fin 3) →* G),
        Function.Surjective φ ∧ CentralExtension G ∧ HasDimension T φ x)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ (G : Type) (_ : Group G) (φ : FreeGroup (Fin 3) →* G)
      (M : Fin 8 ⊕ Fin ⌊r⌋₊ → Fin 8 ⊕ Fin ⌊r⌋₊ → Word),
      Function.Surjective φ ∧ CentralExtension G ∧ HasMatrixDimension M φ r := by
  let x := (r - ⌊r⌋₊) / 8
  have hx : x ∈ Set.Icc (0 : ℝ) (1/8) := by
    constructor <;> unfold x <;> linarith [Nat.floor_le hr, Nat.lt_floor_add_one r]
  obtain ⟨G, inst, φ, hs, hc, hd⟩ := h x hx
  let d : Fin 8 ⊕ Fin ⌊r⌋₊ → Word := Sum.elim (fun _ => T) (fun _ => 0)
  let a : Fin 8 ⊕ Fin ⌊r⌋₊ → ℝ := Sum.elim (fun _ => x) (fun _ => 1)
  have he : ∑ i, a i = r := by
    simp [Fintype.sum_sum_type,a,x]
    ring
  refine ⟨G, inst, φ, diagonal d, hs, hc, ?_⟩
  convert diagonal_dimension d φ a ?_ using 1
  · exact he.symm
  · rintro (i|i)
    · exact hd
    · exact zero_dimension φ

end LampKernel
