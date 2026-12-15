module

public import Matrices.AdelicAdditiveThetaStep

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}
local notation "φ" => algebraMap K (AdeleRing (𝓞 K) K)

def adjacentMean (B : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin a) (Fin a) K)
    (Z : Matrix (Fin n) (Fin a) K) (f : RectAdelic K n a → ℝ≥0∞) :=
  ∑' W : LinearMap.range (sylvester B C), ∫⁻ x in adelicRectCell K n a,
    f ((Z + W.val).map φ - x * C.map φ + B.map φ * x) ∂rectHaar K n a

end
end Matrices.Prescribed
