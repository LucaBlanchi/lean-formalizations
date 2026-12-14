module

public import AiMath.QuantumAGZThreeBitReadout
public import AiMath.QuantumAGZThreeBitFunctions
public import AiMath.QuantumAGZThreeBitCertificates
public import AiMath.QuantumAGZGramAlgorithmReadout

@[expose] public section

namespace AiMath.Quantum
open AiMath.QuantumAGZThreeBit Cslib PaperLib.QueryComplexity
open AiMath.QuantumAGZThreeBitCertificates

theorem readout_three_bit_andor : ReadoutComputableInMod 2 (table 224) 2 := by
  apply readout_of_two_query_gram 3 (by omega) (table 224) andorMatrix
  · exact andor_posSemidef
  · intro x y
    simpa using andor_sum x y
  · exact andor_cross

theorem readout_three_bit_residual : ReadoutComputableInMod 2 (table 194) 2 := by
  apply readout_of_two_query_gram 3 (by omega) (table 194) residualMatrix
  · exact residual_posSemidef
  · intro x y
    simpa using residual_sum x y
  · exact residual_cross

/-- Every three-bit function except a singleton or its complement has an
actual exact two-query algorithm at answer modulus two. -/
theorem readout_three_bit_nonNeedle (f : Cube 3 → Bool) (h : ¬IsNeedle f) :
    ReadoutComputableInMod 2 f 2 := by
  have he : table (encode f) = f := funext (table_encode f)
  rcases function_classification f with hn | hp | hexa | handor | hresidual
  · exact (h hn).elim
  · simpa only [he] using readout_parityFirst (encode f) hp
  · simpa only [he] using readout_orbit readout_exact_orbit_representative hexa
  · simpa only [he] using readout_orbit readout_three_bit_andor handor
  · simpa only [he] using readout_orbit readout_three_bit_residual hresidual

#print axioms readout_three_bit_nonNeedle
end AiMath.Quantum
