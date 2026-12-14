module

public import OdlyzkoPoonen.Probability.UniformAverage

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen

/-- Finite uniform averaging does not depend on the chosen implementation of
the finite-type enumeration. This transports generic library moments to the
concrete word-space instance used by the polynomial model. -/
theorem uniformAverage_fintype_congr {α : Type*} (I J : Fintype α) (f : α → ℝ) :
    @uniformAverage α I f=@uniformAverage α J f := by
  have h : I=J := Subsingleton.elim I J
  cases h
  rfl

end AiMath.Littlewood
