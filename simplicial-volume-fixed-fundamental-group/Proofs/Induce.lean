module

public import Proofs.Wreath

@[expose] public section

namespace DenseSpectrum

open Finset

noncomputable section

def moved (x : compressed) (i : Slot) := i + (x.val.right.toAdd : Slot)

def look (x : compressed) (i : Slot) := x.val.left i

theorem moved_mul (x y : compressed) (i : Slot) : moved (x*y) i = moved y (moved x i) := by
  simp [moved,add_assoc]

theorem look_mul (x y : compressed) (i : Slot) :
    look (x*y) i = look x i * look y (moved x i) := rfl

def induce (v : Profile) (x y : compressed) : ℝ :=
  ∑ i, witness v (look x i) (look y (moved x i))

theorem induce_cocycle (v : Profile) : Cocycle (induce v) := by
  intro x y z
  have he : induce v y z = ∑ i, witness v (look y (moved x i)) (look z (moved y (moved x i))) := by
    have hh := Equiv.sum_comp (Equiv.addRight (x.val.right.toAdd : Slot))
      (fun i => witness v (look y i) (look z (moved y i)))
    exact hh.symm
  rw [he]
  simp only [induce,look_mul,moved_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [witness_cocycle]

theorem induce_bound (v : Profile) (x y : compressed) : |induce v x y| ≤ 234 := by
  unfold induce
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Slot, (18:ℝ) := sum_le_sum (fun _ _ => witness_bounded _ _ _)
    _ = _ := by simp [Slot,ZMod.card];norm_num

def sheetPrimitive (v : Profile) (b : Bool) (x : Base) : ℝ :=
  ∑ i : Slot, primitiveAt v (direction b i) (coordinate b i x)

theorem induced_primitives (v : Profile) (b : Bool) (x y : Base) :
    induce v (j b x) (j b y) = δ (sheetPrimitive v b) x y := by
  have he (i) : moved (j b x) i = i := by
    change i + ((1:Z).toAdd : Slot) = _
    simp
  simp only [induce,he,δ,sheetPrimitive,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  change witness v (sheet b i x) (sheet b i y) = _
  rw [sheet]; simp only [MonoidHom.comp_apply,primitiveAt_spec,δ,map_mul]

theorem sheet_marker (v : Profile) (b : Bool) (n : ℕ) :
    sheetPrimitive v b (marker n) = if b then v.seq n else 0 := by
  unfold sheetPrimitive
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · cases b
    · simp [direction,primitiveAt]
    · simp [direction,primitiveAt,coordinate,primitive_edge _ (marker_mem n),marker_value]
  · intro i _ hi
    rw [coord_marker _ _ hi,primitiveAt_one]

end
end DenseSpectrum
