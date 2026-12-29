module
public import Mathlib.Basic.Real.Basic
@[expose] public section
theorem SimplexRemoval.realCharZero : CharZero ℝ :=
  @IsStrictOrderedRing.toCharZero ℝ Real.semiring Real.partialOrder Real.instIsStrictOrderedRing
