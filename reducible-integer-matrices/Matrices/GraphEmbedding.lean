module

public import Matrices.GraphFamily
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section


namespace Matrices
open Module Submodule
noncomputable section

variable {l k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Basis (Fin l ⊕ Fin k) ℝ E) (Y : Matrix (Fin l) (Fin k) ℚ)

def graphColumn (j : Fin k) : E :=
  b (.inr j) + ∑ i, (Y i j : ℝ) • b (.inl i)

def graphSpace := span ℝ (Set.range (graphColumn b Y))

@[simp] theorem graphColumn_right (j j' : Fin k) :
    b.repr (graphColumn b Y j) (.inr j') = if j = j' then 1 else 0 := by
  simp [graphColumn, map_sum, Finsupp.single_apply]

@[simp] theorem graphColumn_left (i : Fin l) (j : Fin k) :
    b.repr (graphColumn b Y j) (.inl i) = (Y i j : ℝ) := by
  simp [graphColumn, map_sum, Finsupp.single_apply]

theorem graphColumn_independent : LinearIndependent ℝ (graphColumn b Y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (fun x => b.repr x (.inr i)) hc
  simpa [map_sum, Finsupp.finsetSum_apply] using he

theorem graphSpace_finrank : finrank ℝ (graphSpace b Y) = k := by
  rw [graphSpace, finrank_span_eq_card (graphColumn_independent b Y), Fintype.card_fin]

theorem graphSpace_coordinates {x : E} (hx : x ∈ graphSpace b Y) (i : Fin l) :
    b.repr x (.inl i) = ∑ j : Fin k, b.repr x (.inr j) * (Y i j : ℝ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    simp
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx =>
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hx, Finset.mul_sum, mul_assoc]

theorem graphSpace_injective : Function.Injective (graphSpace b) := by
  intro Y Z h
  ext i j
  have hm : graphColumn b Y j ∈ graphSpace b Z := by
    rw [← h]
    exact subset_span (Set.mem_range_self _)
  have he := graphSpace_coordinates b Z hm i
  simpa using he

end
end Matrices
