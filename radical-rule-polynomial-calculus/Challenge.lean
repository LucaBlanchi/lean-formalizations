module
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RadicalPC
open MvPolynomial Finset
variable {σ K : Type} [Field K]

/-- Degree-bounded polynomial calculus. The flag enables the radical inference. -/
inductive Derives (F : Set (MvPolynomial σ K)) (r : Bool) (D : ℕ) :
    MvPolynomial σ K → Prop where
  | input {P : MvPolynomial σ K} : P ∈ F → P.totalDegree ≤ D → Derives F r D P
  | zero : Derives F r D 0
  | add {P Q : MvPolynomial σ K} : Derives F r D P → Derives F r D Q → Derives F r D (P + Q)
  | scale {P : MvPolynomial σ K} (c : K) : Derives F r D P → Derives F r D (c • P)
  | var {P : MvPolynomial σ K} (i : σ) : Derives F r D P → (P * X i).totalDegree ≤ D → Derives F r D (P * X i)
  | root {P : MvPolynomial σ K} : r = true → Derives F r D (P^2) → Derives F r D P

def Boolean (F : Set (MvPolynomial σ K)) := ∀ i, X i ^ 2 - X i ∈ F

def Bound (K : Type) [Field K] (d n : ℕ) :=
  ∀ (σ : Type) [Finite σ] (F : Set (MvPolynomial σ K)), F.Finite → Boolean F →
    Derives F true d 1 → Derives F false n 1

section
variable {J M : Type}

def row (T : Type) [Fintype T] (j : J) : Finset (J × T) := {j} ×ˢ univ

def rowExp (T : Type) [Fintype T] (i : M) (j : J) : (M × J × T) →₀ ℕ :=
  Finsupp.indicator ({i} ×ˢ row T j) fun _ _ => 1

def blockSum (K J T : Type) [Field K] [Fintype J] [Fintype T] (i : M) :
    MvPolynomial (M × J × T) K := ∑ j : J, monomial (rowExp T i j) 1

def family (K M J T : Type) [Field K] [Fintype M] [Fintype J] [Fintype T] :
    Set (MvPolynomial (M × J × T) K) :=
  {P | (∃ x, P = X x ^ 2 - X x) ∨ (∃ i : M, P = (blockSum K J T i)^2) ∨
    P = (∑ i : M, blockSum K J T i) - 1}

end

/-- Linear combinations of bounded products of one input with an arbitrary multiplier.
The additive degree constraint is exact for nonzero products over a field. -/
def staticSpace {σ K : Type} [Field K] (F : Set (MvPolynomial σ K)) (D : ℕ) :=
  Submodule.span K {P | ∃ f ∈ F, ∃ Q : MvPolynomial σ K,
    Q.totalDegree + f.totalDegree ≤ D ∧ P = Q * f}

namespace Size
section
local notation "R" => MvPolynomial σ K

/-- Lists are in reverse chronological order. Earlier lines can be reused freely. -/
inductive Step (F : Set R) (r : Bool) (L : List R) : R → Prop where
  | input {P} : P ∈ F → Step F r L P
  | zero : Step F r L 0
  | linear {P} : P ∈ Submodule.span K {Q | Q ∈ L} → Step F r L P
  | var {P} (i : σ) : P ∈ L → Step F r L (P * X i)
  | root {P : R} : r = true → P^2 ∈ L → Step F r L P

inductive Valid (F : Set R) (r : Bool) : List R → Prop where
  | nil : Valid F r []
  | cons {P L} : Step F r L P → Valid F r L → Valid F r (P :: L)

def cost (L : List R) := (L.map fun P => P.support.card).sum

/-- Record the actual number of applications of the radical inference. -/
inductive Trace (F : Set (MvPolynomial σ K)) : List (MvPolynomial σ K) → ℕ → Prop where
  | nil : Trace F [] 0
  | pc {Q L r} : Step F false L Q → Trace F L r → Trace F (Q :: L) r
  | root {Q : MvPolynomial σ K} {L r} : Q^2 ∈ L → Trace F L r → Trace F (Q :: L) (r+1)

end

section
/-- PC uses only positive literals. PCR also has a separate negative literal. -/
abbrev Sign (pcr : Bool) := { b : Bool // b = false ∨ pcr = true }
abbrev Slot (m : ℕ) := Fin m × Fin m × Unit
abbrev Var (m : ℕ) (pcr : Bool) := Slot m × Bool × Sign pcr

variable {m : ℕ} {pcr : Bool}
def posLit (pcr : Bool) (z : Slot m) (b : Bool) : Var m pcr := (z,b,⟨false,.inl rfl⟩)

def pairSum (K : Type) [Field K] (pcr : Bool) (i : Fin m) : MvPolynomial (Var m pcr) K :=
  ∑ j : Fin m, ∑ b : Bool, X (posLit pcr (i,j,()) b)

def inputs (K : Type) [Field K] (m : ℕ) (pcr : Bool) : Set (MvPolynomial (Var m pcr) K) :=
  {P | (∃ i, P = X i ^ 2 - X i) ∨
    (∃ i : Var m pcr, i.2.2.val = true ∧ P = X (posLit pcr i.1 i.2.1) + X i - 1) ∨
    (∃ i, P = pairSum K pcr i ^ 2) ∨ P = (∑ i : Fin m, pairSum K pcr i) - 1}

end
end Size

variable {F : Set (MvPolynomial σ K)} {D d n : ℕ} {P : MvPolynomial σ K}

/-- Theorem 1 in characteristic zero. No finite degree bound suffices. -/
theorem no_bound [CharZero K] (hd : 2 ≤ d) : ¬Bound K d n := by
  sorry

/-- Theorem 1 in prime characteristic. The best bound for all finite systems. -/
theorem sharp (p : ℕ) [Fact p.Prime] [CharP K p] (hd : 2 ≤ d) :
    Bound K d n ↔ max d (p * (d/2)) ≤ n := by
  sorry

/-- Theorem 2, both degree assertions for the stated range of block lengths. -/
theorem separation (K : Type) [Field K] [CharZero K] (m l : ℕ)
    (hm : 3 ≤ m) (hl : 2*((m+1)/2)-1 ≤ l) (d : ℕ) :
    (Derives (family K (Fin m) (Fin l) Unit) false d 1 ↔ (m+1)/2 + 1 ≤ d) ∧
    (Derives (family K (Fin m) (Fin l) Unit) true d 1 ↔ 2 ≤ d) := by
  sorry

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Section 5. Simulation applies even to derivations of nonconstant lines. -/
theorem elimination (hf : Boolean F) (h : Derives F true D P) :
    Derives F false (max D (p * (D / 2))) P := by
  sorry

def Safe (K : Type) [Field K] (b : ℕ) :=
  ∀ n : ℕ, 0 < n → n ≤ b → (n : K) ≠ 0

def Long (D width num : ℕ) := (if width = 1 then 2*(D-width)+1 else D-width+1) ≤ num

namespace Substitution
variable {M : Type}

def substBlocks (J T : Type) [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
    (a : M → K) : MvPolynomial M K →ₐ[K] MvPolynomial (M × J × T) K :=
  aeval (fun i => C (a i) + blockSum K J T i)

def withBool (J T : Type) [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
    (a : M → K) (F : Set (MvPolynomial M K)) :=
  substBlocks J T a '' F ∪ Set.range (fun x => X x ^ 2 - X x : M × J × T → MvPolynomial (M × J × T) K)

def squareSystem (K : Type) [Field K] (m : ℕ) : Set (MvPolynomial (Fin m) K) :=
  {P | (∃ i, P = X i ^ 2) ∨ P = (∑ i, X i) - 1}

variable {σ : Type}
local notation "A" => MvPolynomial σ K

/-- Ordinary derivations between successive radical conclusions in proof order.
An earlier conclusion can be re-used without incurring another radical step. -/
inductive Steps (D : ℕ) : Set A → List A → Prop where
  | finish {G : Set A} : Derives G false D 1 → Steps D G []
  | take {G : Set A} {P : A} {rest : List A} :
      Derives G false D (P ^ 2) → Steps D (insert P G) rest → Steps D G (P :: rest)

end Substitution


open Substitution

/-- Theorem 4, valid also for infinite sets of input equations. -/
theorem substitution {J T M : Type} [Fintype J] [Fintype T] [Fintype M]
    [DecidableEq J] [DecidableEq T] [DecidableEq M] (a : M → K)
    (ht : 0 < Fintype.card T) (hl : Long D (Fintype.card T) (Fintype.card J))
    (hs : Safe K (D / Fintype.card T)) (G : Set (MvPolynomial M K)) (H : MvPolynomial M K)
    (hd : H.totalDegree ≤ D / Fintype.card T) :
    Derives G false (D / Fintype.card T) H ↔
      Derives (withBool J T a G) false D (substBlocks J T a H) := by
  sorry

/-- Every smaller positive length fails on the equation y+1, in characteristic zero. -/
theorem threshold [CharZero K] {J T : Type} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]
    (hd : 2 ≤ D) (ht : 0 < Fintype.card T) (hl : 0 < Fintype.card J)
    (hs : ¬ Long D (Fintype.card T) (Fintype.card J)) :
    ¬ Derives ({X () + 1} : Set (MvPolynomial Unit K)) false (D / Fintype.card T) 1 ∧
    Derives (withBool J T (fun _ : Unit => (0:K)) {X () + 1}) false D 1 := by
  sorry

theorem square_obstruction {m : ℕ} (hm : 2*D ≤ m+1) (hd : 1 ≤ D) (hs : Safe K D) :
    ¬ Derives (squareSystem K m) false D 1 := by
  sorry

theorem square_degree [CharZero K] (m : ℕ) (hm : 2 ≤ m) :
    Derives (squareSystem K m) false D 1 ↔ (m+1)/2+1 ≤ D := by
  sorry

theorem radical_cost {l : List (MvPolynomial σ K)} (h : Steps D F l) :
    Derives F false (D+(l.map totalDegree).sum) 1 ∧
      (l.map totalDegree).sum ≤ l.length * (D/2) := by
  sorry

theorem radical_count [CharZero K] (m l : ℕ) (hm : 3 ≤ m) (hl : 2*((m+1)/2)-1 ≤ l)
    (ps : List (MvPolynomial (Fin m × Fin l × Unit) K))
    (h : Steps D (family K (Fin m) (Fin l) Unit) ps) :
    (m+1)/2+1 ≤ D + ps.length * (D/2) := by
  sorry

/-- Theorem 2, PC size. Every ordinary list refutation has at least 2^k monomials. -/
theorem pc_size [CharZero K] {m k : ℕ} (hk : 2 ≤ k) (hm : 2*k ≤ m+1)
    {A : List (MvPolynomial (Size.Var m false) K)}
    (hl : Size.Valid (Size.inputs K m false) false A) (one : 1 ∈ A) :
    2^k ≤ Size.cost A := by
  sorry

/-- Theorem 2, PCR size. The bound with complements, clearing the denominator. -/
theorem pcr_size [CharZero K] {m k : ℕ} (hk : 2 ≤ k) (hm : 2*k ≤ m+1)
    {A : List (MvPolynomial (Size.Var m true) K)}
    (hl : Size.Valid (Size.inputs K m true) false A) (one : 1 ∈ A) :
    4^k ≤ Size.cost A * 3^k := by
  sorry

/-- Theorem 2, radical size. A cubic bound for the explicit radical refutation. -/
theorem short_proof (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) (pcr : Bool) :
    ∃ L, Size.Valid (Size.inputs K m pcr) true L ∧ (1 : MvPolynomial (Size.Var m pcr) K) ∈ L ∧
      Size.cost L ≤ 6*m^3 + 4*m^2 + 2 := by
  sorry

/-- Section 6, size simulation. Explicit multiplicative cost for eliminating n roots. -/
theorem size_simulation {L : List (MvPolynomial σ K)}
    (hf : ∀ P ∈ F, P.totalDegree ≤ D) (h : Size.Trace F L n) (one : 1 ∈ L) :
    ∃ T, Size.Valid F false T ∧ 1 ∈ T ∧
      Size.cost T ≤ Size.cost L * (4 + Size.cost L * (D + Size.cost L + Size.cost L))^n := by
  sorry

/-- Section 6, size versus number of radical steps. Finite inequality for odd and even block counts. -/
theorem size_tradeoff [CharZero K] {m : ℕ} (hm : 3 ≤ m)
    {A : List (MvPolynomial (Size.Var m false) K)}
    (h : Size.Trace (Size.inputs K m false) A n) (one : 1 ∈ A) :
    2^((m+1)/2) ≤ Size.cost A * (4 + Size.cost A * (2 + Size.cost A + Size.cost A))^n := by
  sorry

/-- Section 6, Nullstellensatz. Exact static degree on the family of Theorem 2. -/
theorem static_degree [CharZero K] (m l : ℕ) (hm : 2 ≤ m) (hl : 2*m-1 ≤ l) :
    1 ∈ staticSpace (family K (Fin m) (Fin l) Unit) D ↔ m+1 ≤ D := by
  sorry

/-- Polynomial size forces at least a constant times m / log m radical inferences. -/
theorem logarithmic_tradeoff [CharZero K] {m a : ℕ} (hm : 2^(8*a+4) ≤ m)
    {A : List (MvPolynomial (Size.Var m false) K)}
    (h : Size.Trace (Size.inputs K m false) A n) (one : 1 ∈ A)
    (hs : Size.cost A ≤ m^a) :
    m ≤ 4 * (2*a+3) * (Nat.log 2 m + 1) * n := by sorry

end RadicalPC
