module

public import AiMath.QuantumAGZThreeBitReadout

@[expose] public section

namespace AiMath.Quantum
open AiMath.QuantumAGZThreeBit Cslib PaperLib.QueryComplexity
set_option maxRecDepth 100000

private theorem one_bit_constant : ∀f : Cube 1 → Bool,
    (¬ ∃p : Cube 1, ∃b : Bool, f p = !b ∧ ∀x, x≠p → f x=b) →
      ∃b : Bool, ∀x, f x=b := by decide

private theorem two_bit_affine : ∀f : Cube 2 → Bool,
    (¬ ∃p : Cube 2, ∃b : Bool, f p = !b ∧ ∀x, x≠p → f x=b) →
      ∃c u v : Bool, ∀x, f x=xor c (xor (u && x 0) (v && x 1)) := by decide

theorem readout_one_bit_nonNeedle (f : Cube 1 → Bool) (h : ¬IsNeedle f) :
    ReadoutComputableInMod 2 f 0 := by
  obtain ⟨b,hb⟩ := one_bit_constant f h
  have he : f = fun _ => b := funext hb
  rw [he]
  exact readoutComputableInMod_const b

theorem readout_two_bit_nonNeedle (f : Cube 2 → Bool) (h : ¬IsNeedle f) :
    ReadoutComputableInMod 2 f 1 := by
  obtain ⟨c,u,v,hf⟩ := two_bit_affine f h
  have he : f = fun x => xor c (xor (u && x 0) (v && x 1)) := funext hf
  rw [he]
  exact readout_affine_coords c u v 0 1

#print axioms readout_one_bit_nonNeedle
#print axioms readout_two_bit_nonNeedle
end AiMath.Quantum
