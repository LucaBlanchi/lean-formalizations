module

public import AiMath.QuantumAGZThreeBit

@[expose] public section

namespace AiMath.QuantumAGZThreeBit
open AiMath.Quantum
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The truth table with input000 in its least significant bit. -/
def vectorCode (v : Fin 8→Bool) : ℕ :=
  ∑i : Fin 8,if v i then 2^i.val else 0

 theorem vectorCode_lt : ∀v : Fin 8→Bool,vectorCode v<256 := by decide +kernel

 theorem vectorCode_testBit : ∀(v : Fin 8→Bool) (i : Fin 8),
    (vectorCode v).testBit i.val=v i := by decide +kernel

 theorem inputCode_lt : ∀x : Cube 3,inputCode x<8 := by decide

def inputIndex (x : Cube 3) : Fin 8 :=⟨inputCode x,inputCode_lt x⟩

 theorem decode_inputIndex : ∀x : Cube 3,decode (inputIndex x)=x := by decide

def functionCode (f : Cube 3→Bool) : ℕ :=vectorCode (fun i=>f (decode i))

 theorem functionCode_lt (f : Cube 3→Bool) : functionCode f<256 :=
  vectorCode_lt (fun i=>f (decode i))

def encode (f : Cube 3→Bool) : Fin 256 :=⟨functionCode f,functionCode_lt f⟩

 theorem table_encode (f : Cube 3→Bool) (x : Cube 3) : table (encode f) x=f x := by
  have h:=vectorCode_testBit (fun i=>f (decode i)) (inputIndex x)
  rw [decode_inputIndex] at h
  exact h

 theorem table_andor : ∀x : Cube 3,table 224 x=(x 0 &&(x 1 ||x 2)) := by decide +kernel

 theorem table_residual : ∀x : Cube 3,table 194 x=((x 0 &&x 1)||(!x 0 && !x 1 &&x 2)) := by decide +kernel

/-- The three representatives are EXACT1, AND-OR, and the second MJM residual,
with the latter two numbered as in the computational Gram certificate. -/
 theorem table_classification_certificates : ∀t:Fin 256,Needle t ∨ParityFirst t ∨
    InOrbit 22 t ∨InOrbit 224 t ∨InOrbit 194 t := by decide +kernel

 theorem function_classification (f : Cube 3→Bool) :
    IsNeedle f ∨ParityFirst (encode f) ∨InOrbit 22 (encode f) ∨
      InOrbit 224 (encode f) ∨InOrbit 194 (encode f) := by
  rcases table_classification_certificates (encode f) with h|h|h|h|h
  · left
    have heq : table (encode f)=f :=funext (table_encode f)
    simpa only [heq] using (needle_iff_isNeedle (encode f)).mp h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

#print axioms table_encode
#print axioms function_classification
end AiMath.QuantumAGZThreeBit
