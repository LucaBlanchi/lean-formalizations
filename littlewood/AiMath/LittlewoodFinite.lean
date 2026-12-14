module

public import Std

@[expose] public section
namespace AiMath.Littlewood
/-- Encode signs by fair bits. All sixteen four-bit choices are retained. -/
def sign (b : Bool) : Int := if b then -1 else 1

def bits : List Bool := [false, true]

def samples : List (Bool × Bool × Bool × Bool) :=
  bits.flatMap fun u => bits.flatMap fun v =>
  bits.flatMap fun w => bits.map fun z => (u,v,w,z)

theorem mem_samples : ∀ x : Bool × Bool × Bool × Bool, x ∈ samples := by
  intro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def output (shift : Bool × Bool × Bool × Bool)
    (x : Bool × Bool × Bool × Bool) : Int :=
  sign (shift.1 ^^ (x.1 ^^ x.2.2.1)) +
  sign (shift.2.1 ^^ (x.2.1 ^^ x.2.2.2)) -
  sign (shift.2.2.1 ^^ (x.1 ^^ x.2.2.2)) -
  sign (shift.2.2.2 ^^ (x.2.1 ^^ x.2.2.1))

/-- Section 2.4: each residue has at most twelve of the sixteen preimages,
for every affine shift of the four output bits. -/
theorem four_bit_maximum_atom :
    ∀ a ∈ samples, ∀ k ∈ List.range 8,
      (samples.filter fun x => output a x % 8 == k).length ≤ 12 := by decide

def pairSamples : List (Bool × Bool) :=
  bits.flatMap fun u => bits.map fun v => (u,v)

def pairActive (a b c d : Bool) : Bool := (a != d) || (b != c)

def pairOutput (a b c d : Bool) (x : Bool × Bool) : Int :=
  sign (a ^^ x.1) + sign (b ^^ x.2) -
  sign (c ^^ x.2) - sign (d ^^ x.1)

/-- Section 2.5: activity is invariant under both fresh bits. -/
theorem activity_predictable :
    ∀ a ∈ bits, ∀ b ∈ bits, ∀ c ∈ bits, ∀ d ∈ bits,
    ∀ x ∈ pairSamples,
    pairActive (a ^^ x.1) (b ^^ x.2) (c ^^ x.2) (d ^^ x.1) =
      pairActive a b c d := by decide

/-- At every active step, at most two of four fresh choices pass a given test. -/
theorem two_bit_maximum_atom :
    ∀ a ∈ bits, ∀ b ∈ bits, ∀ c ∈ bits, ∀ d ∈ bits,
    pairActive a b c d = true →
    ∀ k ∈ List.range 8,
      (pairSamples.filter fun x => pairOutput a b c d x % 8 == k).length ≤ 2 := by decide

#print axioms four_bit_maximum_atom
#print axioms activity_predictable
#print axioms two_bit_maximum_atom
end AiMath.Littlewood
