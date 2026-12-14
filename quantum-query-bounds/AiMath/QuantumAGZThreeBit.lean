module

public import AiMath.QuantumAGZNeedles
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Bits
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.QuantumAGZThreeBit
open AiMath.Quantum
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Bit0 of the table corresponds to input000, bit7 to111. -/
def inputCode (x : Cube 3) : ℕ :=
  4*(x 0).toNat+2*(x 1).toNat+(x 2).toNat

def table (t : Fin 256) (x : Cube 3) : Bool :=t.val.testBit (inputCode x)

def decode (t : Fin 8) : Cube 3 :=fun i=>t.val.testBit (2-i.val)

def permutation (p : Fin 6) : Fin 3→Fin 3 :=
  (![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] : Fin 6→Fin 3→Fin 3) p

 theorem permutation_bijective : ∀p,Function.Bijective (permutation p) := by decide

def npnValue (representative : Fin 256) (p : Fin 6) (flip : Fin 8)
    (output : Bool) (x : Cube 3) : Bool :=
  xor (table representative (fun i=>xor (x (permutation p i)) (decode flip i))) output

def InOrbit (representative t : Fin 256) : Prop :=
  ∃p:Fin 6,∃flip:Fin 8,∃output:Bool,∀x:Cube 3,npnValue representative p flip output x=table t x
instance (r t : Fin 256) : Decidable (InOrbit r t) :=inferInstanceAs
  (Decidable (∃p:Fin 6,∃flip:Fin 8,∃output:Bool,∀x:Cube 3,npnValue r p flip output x=table t x))

def pairLeft : Fin 3→Fin 3:=![0,0,1]
def pairRight : Fin 3→Fin 3:=![1,2,2]
def pairOther : Fin 3→Fin 3:=![2,1,0]

/-- Coordinates remaining after an exact query of the indicated pair parity. -/
def parityInput (pair : Fin 3) (parity a b : Bool) : Cube 3 :=fun i=>
  if i=pairLeft pair then a else if i=pairRight pair then xor a parity else b

def AffineBranch (t : Fin 256) (pair : Fin 3) (parity : Bool) : Prop :=
  ∃c u v:Bool,∀a b:Bool,table t (parityInput pair parity a b)=
    xor c (xor (u &&a) (v &&b))
instance (t : Fin 256) (p : Fin 3) (z : Bool) : Decidable (AffineBranch t p z) :=inferInstanceAs
  (Decidable (∃c u v:Bool,∀a b:Bool,table t (parityInput p z a b)=xor c (xor (u &&a) (v &&b))))

def ParityFirst (t : Fin 256) : Prop :=∃p:Fin 3,∀z:Bool,AffineBranch t p z
instance (t : Fin 256) : Decidable (ParityFirst t) :=inferInstanceAs
  (Decidable (∃p:Fin 3,∀z:Bool,AffineBranch t p z))

def Needle (t : Fin 256) : Prop :=
  ∃x₀:Cube 3,∃b:Bool,∀x:Cube 3,table t x=if x=x₀ then !b else b
instance (t : Fin 256) : Decidable (Needle t) :=inferInstanceAs
  (Decidable (∃x₀:Cube 3,∃b:Bool,∀x:Cube 3,table t x=if x=x₀ then !b else b))

 theorem needle_iff_isNeedle (t : Fin 256) : Needle t↔IsNeedle (table t) := by
  exact (isNeedle_iff_indicator (table t)).symm

/-- Exhaustive finite classification. All four alternatives are combinatorial;
no claim about query circuits is assumed here. -/
 theorem table_classification : ∀t:Fin 256,Needle t ∨ParityFirst t ∨
    InOrbit 22 t ∨InOrbit 7 t ∨InOrbit 25 t := by decide

/-- Concrete refutations of the proposed smaller classification. -/
 theorem residual_seven : ¬Needle 7 ∧¬ParityFirst 7 ∧¬InOrbit 22 7 := by decide

 theorem residual_twentyfive : ¬Needle 25 ∧¬ParityFirst 25 ∧¬InOrbit 22 25 := by decide

#print axioms table_classification
#print axioms residual_seven
end AiMath.QuantumAGZThreeBit
