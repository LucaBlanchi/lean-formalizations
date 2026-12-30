module

public import Proofs.FailureData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Failure
open Filter Topology MeasureTheory
open scoped NNReal

set_option maxHeartbeats 800000 in
theorem checked : sumBits 8 bad = 0 ∧
    3000*sumBits 8 (fun b => massInt b * upper b) < 3992 * total^8 * scale := by
  decide +kernel


end Failure

end ManovaMoments
