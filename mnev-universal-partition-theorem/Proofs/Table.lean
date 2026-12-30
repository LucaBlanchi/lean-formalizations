module

public import Proofs.Place

@[expose] public section

namespace Mnev.Table
open Side
variable {X K : Type}

/-- Description of a directed segment in a four-point block.
For a vertical segment store the sign of the height difference.
For a sloping segment store the direction in x and the base position
of its slope. A comparison can replace equality at that position. -/
inductive Edge (X K : Type)
  | vertical (dz : Ordering)
  | slope (dx : Ordering) (position : X) (probe : Option K)

/-- Each off-base label stores a level, a corner and a constant number
of direction and orientation entries indexed by the four corners. -/
structure Vertex (X K : Type) where
  rank : ℕ
  side : Side
  edge : Side → Edge X K
  inner : Side → Side → Ordering

abbrev Code (X K : Type) := Option X ⊕ Vertex X K

def act : Ordering → Ordering → Ordering
  | .lt, s => s.swap
  | .eq, _ => .eq
  | .gt, s => s

def axial (v : Vertex X K) : Bool := v.side == A || v.side == B

/-- Sign of the first x coordinate minus the second for increasing levels. -/
def apart (p q : Vertex X K) : Ordering :=
  if axial p then if axial q then .eq else .lt else .gt

def paired (p q r : Vertex X K) : Ordering :=
  match p.edge q.side with
  | .vertical dz => act dz (if p.rank < r.rank then (apart p r).swap else apart r p)
  | .slope dx _ _ => if p.rank < r.rank then dx else dx.swap

def ordered (p q r : Vertex X K) : Ordering :=
  if axial p then if axial q then if axial r then .eq else .lt else .gt else .lt

def off (p q r : Vertex X K) : Ordering :=
  if p.rank = q.rank then
    if q.rank = r.rank then p.inner q.side r.side else paired p q r
  else if q.rank = r.rank then paired q r p
  else if r.rank = p.rank then paired r p q
  else if p.rank < q.rank then
    if q.rank < r.rank then ordered p q r
    else if r.rank < p.rank then ordered r p q else (ordered p r q).swap
  else if r.rank < q.rank then (ordered r q p).swap
  else if r.rank < p.rank then ordered q r p else (ordered q p r).swap

variable [LinearOrder X]

def compareBase (x y : X) : Ordering :=
  if x < y then .lt else if x = y then .eq else .gt

def hit (σ : K → Ordering) (i : X) (k : Option K) (j : X) : Ordering :=
  if i = j then match k with
    | none => .eq
    | some l => (σ l).swap
  else compareBase i j

def cross (σ : K → Ordering) (b : Option X) : Edge X K → Ordering
  | .vertical dz => if b.isSome then dz else .eq
  | .slope dx i k => match b with
    | none => dx.swap
    | some j => act dx (hit σ i k j)

def one (σ : K → Ordering) (b : Option X) (p q : Vertex X K) : Ordering :=
  if p.rank = q.rank then cross σ b (p.edge q.side)
  else if p.rank < q.rank then if b.isSome then .lt else apart p q
  else if b.isSome then .gt else (apart q p).swap

def two : Option X → Option X → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some i, some j => compareBase j i

/-- One table entry, by a bounded decision tree on three records and
at most one lookup in the prescribed signs. No real inputs. -/
def lookup (σ : K → Ordering) : Code X K → Code X K → Code X K → Ordering
  | .inl _, .inl _, .inl _ => .eq
  | .inl i, .inl j, .inr _ => two j i
  | .inl i, .inr _, .inl k => two i k
  | .inr _, .inl j, .inl k => two k j
  | .inl i, .inr j, .inr k => one σ i j k
  | .inr i, .inl j, .inr k => one σ j k i
  | .inr i, .inr j, .inl k => one σ k i j
  | .inr i, .inr j, .inr k => off i j k

end Mnev.Table

namespace Mnev

/-- A common table of bounded records indexed by the labels, after
numbering the labels, base positions and input signs by finite ordinals.
All three indices address fixed-width records independently of σ. -/
def Encoded {K E : Type} [Fintype E] (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∃ (m n : ℕ) (labels : E ≃ Fin (Fintype.card E)) (outputs : K ≃ Fin m)
      (code : Fin (Fintype.card E) → Table.Code (Fin n) (Fin m)),
    m ≤ Fintype.card E ∧ n ≤ Fintype.card E ∧
    (∀ i v, code i = .inr v → v.rank < Fintype.card E) ∧
    ∀ σ i j k, χ σ i j k = Table.lookup (σ ∘ outputs.symm)
      (code (labels i)) (code (labels j)) (code (labels k))

end Mnev
