module

public import Proofs.PowerCut
public import Mathlib.LinearAlgebra.Matrix.Notation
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

abbrev Row := Fin 4
abbrev Col := Fin 8

def B : Matrix Row Col ℤ :=
  !![17,0,0,0,-2,-5,-8,-14;
    0,17,0,0,8,-14,-2,5;
    0,0,17,0,10,8,-11,2;
    0,0,0,17,11,2,10,-8]

def C : Matrix Row Row ℤ :=
  !![1000000000,102,101,114;
    102,1000000000,0,70;
    101,0,1000000000,0;
    114,70,0,1000000000]

def V : Matrix Row Col ℤ :=
  !![17000000000,1734,1717,1938,-1999996920,-5000000392,-8000000175,-14000000200;
    1734,17000000000,0,1190,8000000566,-14000000370,-2000000116,4999998012;
    1717,0,17000000000,0,9999999798,7999999495,-11000000808,1999998586;
    1938,1190,0,17000000000,11000000332,1999998450,9999998948,-8000001246]

def den : ℤ := 289000000000
def high : ℤ := 1000000000000
def num : ℤ := 998000000001999
def total : ℤ := 997999999999002000
def scale : ℤ := 10000000000000000

def value (x : Bool) : ℤ := if x then high else 1
def likelihood (x : Bool) : ℤ := if x then num else total-num

def sum8 (f : Col → ℤ) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7
def prod8 (f : Col → ℤ) := f 0*f 1*f 2*f 3*f 4*f 5*f 6*f 7
def massInt (b : Bits Col) := prod8 (fun i => likelihood (b i))
def M (b : Bits Col) : Matrix Row Row ℤ :=
  of fun i j => (if i=j then den else 0)+sum8 (fun k => B i k*value (b k)*V j k)

def minor (A : Matrix Row Row ℤ) (i j k l m n : Row) :=
  A i l*(A j m*A k n-A j n*A k m) - A i m*(A j l*A k n-A j n*A k l) +
    A i n*(A j l*A k m-A j m*A k l)

def det4 (A : Matrix Row Row ℤ) :=
  A 0 0*minor A 1 2 3 1 2 3 - A 0 1*minor A 1 2 3 0 2 3 +
  A 0 2*minor A 1 2 3 0 1 3 - A 0 3*minor A 1 2 3 0 1 2

def adjTrace (A : Matrix Row Row ℤ) :=
  minor A 1 2 3 1 2 3 + minor A 0 2 3 0 2 3 +
  minor A 0 1 3 0 1 3 + minor A 0 1 2 0 1 2

def upper (b : Bits Col) : ℤ :=
  den*adjTrace (M b)*scale / det4 (M b) + 1

def sumBits : ∀ n : ℕ, (Bits (Fin n) → ℤ) → ℤ
  | 0,f => f Fin.elim0
  | n+1,f => sumBits n (fun b => f (Fin.cons (α:=fun _ => Bool) false b)) +
      sumBits n (fun b => f (Fin.cons (α:=fun _ => Bool) true b))

def bad (b : Bits Col) : ℤ := if 0 < det4 (M b) then 0 else 1


end Failure

end ManovaMoments
