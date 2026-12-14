module

public import AiMath.QuantumHammingWordOperator

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
namespace BitUnitaryWord

/-- Appending an actual coherent query word preserves the full state error.
There is no intermediate measurement, conditioning, or state reset. -/
theorem run_andThen_distance {n:ℕ} {W:Type*} [Fintype W]
    (A B:BitUnitaryWord n W) (x:Cube n)
    (initial ideal:ValueState (Fin n) (ZMod 2) W) :
    ‖(A.andThen B).run x initial-B.operator x ideal‖=‖A.run x initial-ideal‖ := by
  rw [run_andThen,←operator_apply B x (A.run x initial),←map_sub,(B.operator x).norm_map]

 theorem run_andThen_distance_sq {n:ℕ} {W:Type*} [Fintype W]
    (A B:BitUnitaryWord n W) (x:Cube n)
    (initial ideal:ValueState (Fin n) (ZMod 2) W) :
    ‖(A.andThen B).run x initial-B.operator x ideal‖^2=‖A.run x initial-ideal‖^2 := by
  rw [run_andThen_distance]

#print axioms run_andThen_distance
end BitUnitaryWord
end AiMath.Quantum.Hamming
