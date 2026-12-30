module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

/-! Real phase queries with arbitrary mutually orthogonal active address
subspaces. The unassigned subspace is the idle part of a query. -/
@[expose] public section
noncomputable section
/-- Use one named proof for the numeral 2 in definitions across modules. -/
theorem ParityComposition.twoAtLeastTwo : Nat.AtLeastTwo (1 + 1) := by infer_instance

namespace ParityComposition
open Finset
open scoped Classical

abbrev Cube (A : Type) := A → Bool
abbrev Vec (W : Type) := W → ℝ
abbrev Op (W : Type) := Vec W →ₗ[ℝ] Vec W
abbrev CircuitFn (A W : Type) := Cube A → Vec W → Vec W

def sign (x : Bool) : ℝ := if x then -1 else 1

variable {W A B : Type} [Fintype W] [Fintype A] [Fintype B]

def inner (u v : Vec W) := ∑ i, u i * v i

structure Gate (W : Type) [Fintype W] where
  act : Op W
  preserve : ∀ u v, inner (act u) (act v) = inner u v

structure Oracle (A W : Type) [Fintype W] where
  part : A → Op W
  adj : ∀ i u v, inner (part i u) v = inner u (part i v)
  idem : ∀ i u, part i (part i u) = part i u
  disjoint : ∀ i j, i ≠ j → ∀ u, part i (part j u) = 0

def Oracle.step (P : Oracle A W) (x : Cube A) (v : Vec W) :=
  v + ∑ i, (sign (x i)-1) • P.part i v

inductive Circuit (A W : Type) [Fintype A] [Fintype W] : ℕ → CircuitFn A W → Prop
  | start : Circuit A W 0 (fun _ v => v)
  | free {q U} (h : Circuit A W q U) (G : Gate W) : Circuit A W q (fun x v => G.act (U x v))
  | query {q U} (h : Circuit A W q U) (P : Oracle A W) :
      Circuit A W (q+1) (fun x v => P.step x (U x v))

def combine (x : Cube A) (y : Cube B) : Cube (A ⊕ B) := Sum.elim x y

def xorFn (f : Cube A → Bool) (g : Cube B → Bool) (z : Cube (A ⊕ B)) :=
  Bool.xor (f (z ∘ .inl)) (g (z ∘ .inr))

def parity (A : Type) [Fintype A] (x : Cube A) := decide ((#{i | x i = true}) % 2 = 1)

/-- Characters with repetitions allowed. Their real span gives the
multilinear polynomials of degree strictly below d on the sign cube. -/
def character {n : ℕ} (a : Fin n → A) (x : Cube A) := ∏ j, sign (x (a j))

def low (A : Type) (d : ℕ) : Submodule ℝ (Vec (Cube A)) :=
  Submodule.span ℝ {u | ∃ n < d, ∃ a : Fin n → A, u = character a}

def strict (f : Cube A → Bool) (u : Vec (Cube A)) := ∀ x, 0 < sign (f x)*u x

def td (f : Cube A → Bool) := sInf {n : ℕ | ∃ u ∈ low A (n+1), strict f u}

def dual (ψ : Vec (Cube B)) (d : ℕ) :=
  (∑ y, |ψ y|) = 1 ∧ ∀ u ∈ low B d, inner ψ u = 0

def amplitude (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a b : Vec W),
    Circuit A W t U ∧ inner a a = 1 ∧ inner b b = 1 ∧
    ∀ x, 1-2*ε ≤ sign (f x)*inner b (U x a)

def phase (f : Cube A → Bool) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a b : Vec W),
    Circuit A W t U ∧ inner a a = 1 ∧ inner b b = 1 ∧
    ∀ x, U x a = sign (f x) • b

def decision (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a : Vec W) (M : Gate W),
    Circuit A W t U ∧ inner a a = 1 ∧ (∀ u, M.act (M.act u) = u) ∧
    ∀ x, 1-2*ε ≤ sign (f x)*inner (U x a) (M.act (U x a))

def L (f : Cube A → Bool) (ε : ℝ) := sInf {t | amplitude f ε t}
def L₀ (f : Cube A → Bool) := sInf {t | phase f t}
def Q (f : Cube A → Bool) (ε : ℝ) := sInf {t | decision f ε t}
def error (f : Cube A → Bool) (t : ℕ) := sInf {ε : ℝ | 0 ≤ ε ∧ decision f ε t}


section

open Finset
open scoped Classical

def conjunction (A : Type) (x : Cube A) := decide (x = fun _ => true)

def sos {A : Type} (f : Cube A → Bool) (q : ℕ) :=
  ∀ b : Bool, ∃ (I : Type) (_ : Fintype I) (v : Cube A → Vec I),
    (∀ i, (fun x => v x i) ∈ low A (q+1)) ∧ ∀ x, inner (v x) (v x) = if f x = b then 1 else 0

def sosCost {A : Type} (f : Cube A → Bool) := sInf {q | sos f q}

end

section

open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


def letter (x : Cube A) : Option A → ℝ
  | none => 1
  | some i => sign (x i)

def word (l : List (Option A)) (x : Cube A) := (l.map (letter x)).prod

def runWord (D : Option A → Op H) (l : List (Option A)) (v : Vec H) :=
  l.foldr (fun i z => D i z) v

def contractive (D : Option A → Op H) :=
  ∀ i w, inner (D i w) (D i w) ≤ inner w w

/-- For levels t ≥ card A every character occurs as a word. The values of
a Fourier test therefore specify a unique real functional on the cube.
Here it is represented by its signed masses, without normalizing the
endpoints, since the ratio is unchanged by a common rescaling. -/
def fcbLE (p : Vec (Cube A)) (t : ℕ) (r : ℝ) :=
  ∀ (H : Type) (_ : Fintype H) (u v : Vec H) (D : Option A → Op H)
    (μ : Vec (Cube A)), contractive D → inner u u = inner v v → 0 < inner v v →
    (∀ l : List (Option A), l.length = t → inner u (runWord D l v) = inner μ (word l)) →
    |inner μ p| ≤ r * inner v v

end

section

namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


def lin (D : Finset (Finset A)) := ∅ ∈ D ∧ ∀ u ∈ D, ∀ v ∈ D, u ∆ v ∈ D
def mask (s : Finset A) (x : Cube A) := ∏ i ∈ s, sign (x i)
def test (D : Finset (Finset A)) (x : Cube A) := decide (∀ s ∈ D, mask s x = 1)
attribute [local instance] ParityComposition.twoAtLeastTwo in
def tail (n q : ℕ) : ℝ := (#{s : Finset (Fin n) | q < #s}:ℝ) / 2^n

end Code
end

section

open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] {q r j : ℕ}


open scoped symmDiff

def supportWord : List (Option A) → Finset A
  | [] => ∅
  | none :: l => supportWord l
  | some i :: l => {i} ∆ supportWord l

attribute [local instance] ParityComposition.twoAtLeastTwo in
def coeff (p : Vec (Cube A)) (s : Finset A) :=
  inner (Code.mask s) p / 2^Fintype.card A

def FourierBound (p : Vec (Cube A)) (t : ℕ) (r : ℝ) :=
  ∀ (H : Type) (_ : Fintype H) (u v : Vec H) (D : Option A → Op H) (c : Finset A → ℝ),
    contractive D → inner u u = 1 → inner v v = 1 →
    (∀ l : List (Option A), l.length = t → inner u (runWord D l v) = c (supportWord l)) →
    |∑ s, coeff p s * c s| ≤ r

end
open Finset
open scoped Classical

variable {A B W : Type} [Fintype A] [Fintype B] [Fintype W]

/-! Real and complex models for exact query budgets. Idle calls allow padding. -/
/-- Real part of the Hermitian product. Its diagonal is the squared norm. -/
def realPart (u v : W → ℂ) : ℝ :=
  ∑ i, ((u i).re * (v i).re + (u i).im * (v i).im)

structure UnitaryGate (W : Type) [Fintype W] where
  act : (W → ℂ) →ₗ[ℂ] (W → ℂ)
  preserve : ∀ u v, realPart (act u) (act v) = realPart u v


abbrev CCircuitFn (A W : Type) := Cube A → (W → ℂ) → W → ℂ

/-- Coordinate phase oracles in the eigenbasis of the bit flip. -/
inductive CCircuit (A W : Type) [Fintype W] : ℕ → CCircuitFn A W → Prop
  | start : CCircuit A W 0 (fun _ z => z)
  | free {q U} (h : CCircuit A W q U) (G : UnitaryGate W) :
      CCircuit A W q (fun x z => G.act (U x z))
  | query {q U} (h : CCircuit A W q U) (p : W → Option A) :
      CCircuit A W (q+1) (fun x z i => (letter x (p i) : ℂ)*U x z i)

def herm (u v : W → ℂ) : ℂ := ⟨realPart u v,realPart (Complex.I • u) v⟩

def celement (p : Vec (Cube A)) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A W) (a b : W → ℂ),
    CCircuit A W t U ∧ realPart a a = 1 ∧ realPart b b = 1 ∧
    ∀ x, herm b (U x a) = (p x : ℂ)

def cphase (f : Cube A → Bool) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A W) (a b : W → ℂ),
    CCircuit A W t U ∧ realPart a a = 1 ∧ realPart b b = 1 ∧
    ∀ x,U x a = (sign (f x):ℂ) • b

attribute [local instance] ParityComposition.twoAtLeastTwo in
def cdecision (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A W) (a : W → ℂ) (M : UnitaryGate W),
    CCircuit A W t U ∧ realPart a a = 1 ∧ (∀ u, M.act (M.act u) = u) ∧
    ∀ x,1-2*ε ≤ sign (f x)*realPart (U x a) (M.act (U x a))

def bitCall (p : W → Option A) (x : Cube A) (v : Bool × W → ℂ) (i : Bool × W) :=
  v (Bool.xor i.1 ((p i.2).elim false x),i.2)

inductive BitCircuit (A W : Type) [Fintype W] : ℕ → CCircuitFn A (Bool × W) → Prop
  | start : BitCircuit A W 0 (fun _ z => z)
  | free {q U} (h : BitCircuit A W q U) (G : UnitaryGate (Bool × W)) :
      BitCircuit A W q (fun x z => G.act (U x z))
  | query {q U} (h : BitCircuit A W q U) (p : W → Option A) :
      BitCircuit A W (q+1) (fun x z => bitCall p x (U x z))

def bitPhase (f : Cube A → Bool) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A (Bool × W)) (a b : Bool × W → ℂ),
    BitCircuit A W t U ∧ realPart a a = 1 ∧ realPart b b = 1 ∧
    ∀ x,U x a = (sign (f x):ℂ) • b

attribute [local instance] ParityComposition.twoAtLeastTwo in
def bitDecision (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A (Bool × W))
    (a : Bool × W → ℂ) (M : UnitaryGate (Bool × W)),
    BitCircuit A W t U ∧ realPart a a = 1 ∧ (∀ u, M.act (M.act u) = u) ∧
    ∀ x,1-2*ε ≤ sign (f x)*realPart (U x a) (M.act (U x a))

attribute [local instance] ParityComposition.twoAtLeastTwo in
def component (M : UnitaryGate W) (b : Bool) (u : W → ℂ) :=
  (2:ℂ)⁻¹ • (u + (sign b:ℂ) • M.act u)

def probability (M : UnitaryGate W) (b : Bool) (u : W → ℂ) :=
  realPart (component M b u) (component M b u)

def bitElement (p : Vec (Cube A)) (q : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A (Bool × W)) (a b : Bool × W → ℂ),
    BitCircuit A W q U ∧ realPart a a = 1 ∧ realPart b b = 1 ∧
    ∀ x,realPart b (U x a) = p x

def element (p : Vec (Cube A)) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a b : Vec W),
    Circuit A W t U ∧ inner a a = 1 ∧ inner b b = 1 ∧ ∀ x,inner b (U x a) = p x

def fcbNorm (p : Vec (Cube A)) (t : ℕ) := sInf {r : ℝ | FourierBound p t r}

def blockCompose (f : Cube A → Bool) (g : Cube B → Bool) (x : Cube (A × B)) :=
  f (fun i => g (fun j => x (i,j)))

def literal (g : Cube B → Bool) := ∃ i b,∀ x,g x = Bool.xor b (x i)

def batch (s : W → Finset A) (x : Cube A) (v : Vec W) : Vec W :=
  fun w => Code.mask (s w) x * v w

attribute [local instance] ParityComposition.twoAtLeastTwo in
def parallel (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (s : W → Finset A) (a : Vec W) (M : Gate W),
    (∀ i,#(s i) ≤ q) ∧ inner a a = 1 ∧ (∀ u,M.act (M.act u) = u) ∧
    ∀ x,1-2*ε ≤ sign (f x)*inner (batch s x a) (M.act (batch s x a))

def parallelError (f : Cube A → Bool) (q : ℕ) := sInf {ε : ℝ | 0 ≤ ε ∧ parallel f ε q}

def parallelCost (f : Cube A → Bool) := sInf {q | parallel f 0 q}

def squares (p : Vec (Cube A)) (q : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (v : Cube A → Vec I),
    (∀ i, (fun x => v x i) ∈ low A (q+1)) ∧ ∀ x, inner (v x) (v x) = p x

def relaxed (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :=
  ∃ p,squares p q ∧ squares (1-p) q ∧ ∀ x,|p x - (if f x then 1 else 0)| ≤ ε

def sosError (f : Cube A → Bool) (q : ℕ) := sInf {ε : ℝ | 0 ≤ ε ∧ relaxed f ε q}

def scheduled (s : W → List (Option A)) (x : Cube A) (v : W → ℂ) (i : W) :=
  (word (s i) x:ℂ)*v i

attribute [local instance] ParityComposition.twoAtLeastTwo in
def cparallel (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (s : W → List (Option A)) (a : W → ℂ) (M : UnitaryGate W),
    (∀ i,(s i).length = q) ∧ realPart a a = 1 ∧ (∀ u,M.act (M.act u) = u) ∧
    ∀ x,1-2*ε ≤ sign (f x)*realPart (scheduled s x a) (M.act (scheduled s x a))

def complexLow (A : Type) (d : ℕ) : Submodule ℂ (Cube A → ℂ) :=
  Submodule.span ℂ {u | ∃ n < d, ∃ a : Fin n → A, u = fun x => (character a x:ℂ)}

def complexSquares (p : Vec (Cube A)) (q : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (v : Cube A → I → ℂ),
    (∀ i, (fun x => v x i) ∈ complexLow A (q+1)) ∧ ∀ x, realPart (v x) (v x) = p x

def restrictedCosts (n : ℕ) (ε : ℝ) :=
  {q : ℕ | ∃ f : Cube (Fin n) → Bool, sosCost f ≤ n/2 ∧ Q f ε = q}

/-- Each source bit is a constant or one target variable, possibly complemented. -/
def projects {A B : Type} (f : Cube A → Bool) (g : Cube B → Bool) :=
  ∃ (p : A → Option B) (b : A → Bool),∀ x,
    f (fun i => Bool.xor (b i) ((p i).elim false x)) = g x

namespace Fano

abbrev Select (k : ℕ) := (Fin 3 × Bool) ⊕ Fin k
abbrev Bits (k : ℕ) := Select k ⊕ Fin 7

def line : Fin 7 → Fin 3 → Fin 7 :=
  ![![0,1,2],![0,3,4],![0,5,6],![1,3,5],![1,4,6],![2,3,6],![2,4,5]]

def select {k : ℕ} (x : Cube (Select k)) (i : Fin 3) :=
  Bool.xor (x (.inl (i,true))) (x (.inl (i,false)))

def block (k : ℕ) (s : Cube (Fin 3) → Fin 7) (x : Cube (Bits k)) :=
  Bool.xor (parity _ (x ∘ Sum.inl)) (parity _ (x ∘ Sum.inr ∘ line (s (select (x ∘ Sum.inl)))))

end Fano

namespace Code
open scoped symmDiff
variable [DecidableEq A]

def missing (D : Finset (Finset A)) (r : ℕ) :=
  sInf {m : ℕ | ∃ s : Finset A,#{u ∈ D | r < #(u ∆ s)} = m}

def distance (D : Finset (Finset A)) (s : Finset A) :=
  sInf {j : ℕ | ∃ u ∈ D,#(u ∆ s) = j}

def radius (D : Finset (Finset A)) := univ.sup (distance D)

end Code

namespace Blocks
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Domain (n : I → ℕ) := Σ i,Fin (n i)

def andParity (n : I → ℕ) (x : Cube (Domain n)) :=
  decide (∀ i,parity (Fin (n i)) (fun j => x ⟨i,j⟩) = true)

def cost (n : I → ℕ) := ∑ i,(n i+1)/2

end Blocks

theorem extraction {t d : ℕ} {ψ : Vec (Cube B)} {U : CircuitFn (A ⊕ B) W}
    (hU : Circuit (A ⊕ B) W t U) (h : dual ψ d) :
    ∃ (J K : Vec W →ₗ[ℝ] Vec (Cube B × W)) (V : CircuitFn A (Cube B × W)),
      (∀ u v, inner (J u) (J v) = inner u v) ∧
      (∀ u v, inner (K u) (K v) = inner u v) ∧ Circuit A (Cube B × W) (t-d) V ∧
      ∀ x v w, inner (K w) (V x (J v)) = ∑ y, ψ y*inner w (U (combine x y) v) := by sorry

theorem cancellation {t d : ℕ} {ψ : Vec (Cube B)} {U : CircuitFn (A ⊕ B) W}
    (hU : Circuit (A ⊕ B) W t U) (h : dual ψ d) (ht : t < d)
    (x : Cube A) (v w : Vec W) : ∑ y, ψ y*inner w (U (combine x y) v) = 0 := by sorry

theorem costs (f : Cube A → Bool) {ε : ℝ} (h : 0 ≤ ε) :
    amplitude f ε (L f ε) ∧ phase f (L₀ f) ∧ decision f ε (Q f ε) ∧
    L f 0 = L₀ f ∧ Q f ε = (L f ε+1)/2 := by sorry

theorem threshold (g : Cube B → Bool) :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1/2 → td g ≤ L g ε) ∧
    (∃ ε : ℝ, 0 ≤ ε ∧ ε < 1/2 ∧ L g ε = td g) := by sorry

theorem xor_inequalities (f : Cube A → Bool) (g : Cube B → Bool) {ε : ℝ}
    (h : 0 ≤ ε) (he : ε < 1/2) :
    L f ε + td g ≤ L (xorFn f g) ε ∧ L (xorFn f g) ε ≤ L f ε + L₀ g := by sorry

theorem parity_costs (f : Cube A → Bool) (B : Type) [Fintype B] {ε : ℝ}
    (h : 0 ≤ ε) (he : ε < 1/2) :
    td (parity B) = Fintype.card B ∧ L₀ (parity B) = Fintype.card B ∧
      L (xorFn f (parity B)) ε = L f ε + Fintype.card B := by sorry

theorem parity_errors (f : Cube A → Bool) {m : ℕ} (hB : Fintype.card B = 2*m) (r : ℕ) :
    error (xorFn f (parity B)) (r+m) = error f r := by sorry

theorem additive_phase_block (g : Cube B → Bool) (d : ℕ) :
    (∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ), 0 ≤ ε → ε < 1/2 →
      L (xorFn f g) ε = L f ε + d) ↔ td g = d ∧ L₀ g = d := by sorry

theorem additive_block (g : Cube B → Bool) (m : ℕ) :
    (∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ), 0 ≤ ε → ε < 1/2 →
      Q (xorFn f g) ε = Q f ε + m) ↔ td g = 2*m ∧ L₀ g = 2*m := by sorry

theorem approximate_bound (f : Cube A → Bool) (g : Cube B → Bool) {ε δ : ℝ} {d : ℕ}
    (hε : 0 ≤ ε) (h : ε < 1/2) (hδ : 0 < δ) (k : δ < 1/2) (hk : ε + (1-ε)*δ < 1/2)
    (hd : ∀ u ∈ low B d, ¬ ∀ x, |sign (g x)-u x| ≤ 1-2*δ) :
    L f (ε+(1-ε)*δ) + d ≤ L (xorFn f g) ε := by sorry

theorem transitive_case (g : Cube A → Bool) (hne : ∃ x y, g x ≠ g y)
    (ht : ∀ i j, ∃ e : A ≃ A, e i = j ∧ ∀ x : Cube A, g (x ∘ e) = g x)
    (hd : td g = L₀ g) :
    ∃ b, ∀ x, g x = Bool.xor (parity A x) b := by sorry

theorem phase_limit (A : Type) [Fintype A] [Nonempty A] :
    (∀ g : Cube A → Bool, L₀ g ≤ 2*Fintype.card A-1) ∧
      L₀ (conjunction A) = 2*Fintype.card A-1 := by sorry

theorem exact_separation (A B : Type) [Fintype A] [Fintype B] [Nonempty A] :
    Q (xorFn (conjunction A) (parity B)) 0 = Fintype.card A + Fintype.card B/2 ∧
    sosCost (xorFn (conjunction A) (parity B)) =
      max (Fintype.card A) ((Fintype.card A + Fintype.card B + 1)/2) ∧
    sos (xorFn (conjunction A) (parity B))
      (max (Fintype.card A) ((Fintype.card A + Fintype.card B + 1)/2)) := by sorry

theorem fourier_stable (A : Type) [Fintype A] [Nonempty A] {t : ℕ} (ht : 2*Fintype.card A-1 ≤ t)
    (p : Vec (Cube A)) (r : ℝ) :
    FourierBound p t r ↔ ∀ x, |p x| ≤ r := by sorry

theorem fourier_sharp {n t : ℕ} (a : n ≤ t) (b : t < 2*n-1) :
    ∃ (I : Type) (_ : Fintype I) (f : Cube I → Bool), Fintype.card I = n ∧
      ¬ FourierBound (fun x => sign (f x)) t 1 ∧ FourierBound (fun x => sign (f x)) (t+1) 1 := by sorry

theorem balanced_squares (f : Cube A → Bool) (B : Type) [Fintype B] {q : ℕ}
    (hA : Fintype.card A = 2*q) (hB : Fintype.card B = 2*q) {ε : ℝ} (p : 0 ≤ ε) (k : ε < 1/2) :
    sos (xorFn f (parity B)) (2*q) ∧ Q (xorFn f (parity B)) ε = Q f ε + q := by sorry

open scoped symmDiff

theorem code_bounds [DecidableEq A] {D : Finset (Finset A)} {r l : ℕ}
    (h : Code.lin D) (hd : 1 < #D) (hl : l ≤ #D) (p : 0 < l)
    (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    (s : Finset A) (hs : #{u ∈ D | #(u ∆ s) ≤ r} = l) :
    (#D-l:ℝ)/((#D-l:ℝ)+(#D-1:ℝ)*l) ≤ error (Code.test D) r ∧
      error (Code.test D) r ≤ (#D-l:ℝ)^2/((#D-l:ℝ)^2+l^2) := by sorry

theorem leakage_bound [DecidableEq A] {D : Finset (Finset A)} {r l : ℕ} {ε : ℝ}
    (h : Code.lin D) (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    (hl : l ≤ #D) (f : Cube A → Vec W) (hf : ∀ i, (fun x => f x i) ∈ low A (r+1))
    (hf₁ : ∀ x, Code.test D x = true → 1-ε ≤ inner (f x) (f x))
    (hf₀ : ∀ x, Code.test D x = false → inner (f x) (f x) ≤ ε) :
    (#D-l:ℝ)*(1-ε) ≤ (#D-1:ℝ)*l*ε := by sorry

open Real Filter Topology
open Code

theorem code_gap {a b q r : ℕ} (u : 0 < a) (l : q < a) (v : 2*b ≤ q) (e : r+b = q)
    (p₁ : 0 < tail a r) (p₂ : tail a r ≤ 1/2) (y : 16*a*tail a q ≤ tail a r^2) :
    ∃ E : Finset (Finset (Fin a)), #E ≤ a ∧
      sos (xorFn (test E) (parity (Fin (2*b)))) q ∧
      tail a r^2/(8*a:ℝ)^2 ≤ error (xorFn (test E) (parity (Fin (2*b)))) q ∧
      error (xorFn (test E) (parity (Fin (2*b)))) q ≤ 4*tail a r^2 := by sorry

theorem error_exponent (q : ℕ → ℕ)
    (p : Tendsto (fun n => (2*(q n:ℝ)-n)/√(n*log n)) atTop atTop)
    (z : Tendsto (fun n => (2*(q n:ℝ)-n)/n) atTop (𝓝 0)) :
    let b := fun n => 2*q n-n
    let a := fun n => n-2*b n
    ∃ E : ∀ n, Finset (Finset (Fin (a n))),
      let f := fun n => xorFn (test (E n)) (parity (Fin (2*b n)))
      (∀ᶠ n in atTop, a n + 2*b n = n ∧ #(E n) ≤ a n ∧ sos (f n) (q n) ∧
        0 < error (f n) (q n) ∧ 0 < tail n (q n) ∧ tail n (q n) < 1) ∧
      Tendsto (fun n => log (error (f n) (q n)) / log (tail n (q n))) atTop (𝓝 2) := by sorry

theorem bit_queries (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :
    (bitDecision f ε q ↔ decision f ε q) ∧ (bitPhase f q ↔ phase f q) ∧
    (cdecision f ε q ↔ decision f ε q) ∧ (cphase f q ↔ phase f q) := by sorry

theorem bit_readout (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :
    bitDecision f ε q ↔
      ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A (Bool × W))
        (a : Bool × W → ℂ) (M : UnitaryGate (Bool × W)),
        BitCircuit A W q U ∧ realPart a a = 1 ∧ (∀ u,M.act (M.act u) = u) ∧
        ∀ x,probability M (!(f x)) (U x a) ≤ ε := by sorry

theorem bit_extraction {t d : ℕ} {ψ : Vec (Cube B)} {U : CCircuitFn (A ⊕ B) (Bool × W)}
    (hU : BitCircuit (A ⊕ B) W t U) (h : dual ψ d) :
    ∃ (H : Type) (_ : Fintype H) (J K : (Bool × W → ℂ) →ₗ[ℂ] (Bool × H → ℂ))
      (V : CCircuitFn A (Bool × H)),
      (∀ u v,herm (J u) (J v) = herm u v) ∧
      (∀ u v,herm (K u) (K v) = herm u v) ∧ BitCircuit A H (t-d) V ∧
      ∀ x v w,herm (K w) (V x (J v)) = ∑ y,(ψ y:ℂ)*herm w (U (combine x y) v) := by sorry

theorem bit_cancellation {t d : ℕ} {ψ : Vec (Cube B)} {U : CCircuitFn (A ⊕ B) (Bool × W)}
    (hU : BitCircuit (A ⊕ B) W t U) (h : dual ψ d) (ht : t < d) (x : Cube A)
    (v w : Bool × W → ℂ) : ∑ y,(ψ y:ℂ)*herm w (U (combine x y) v) = 0 := by sorry

theorem fano_blocks (k : ℕ) {s : Cube (Fin 3) → Fin 7} (hs : Function.Surjective s) :
    td (Fano.block k s) = 9+k ∧ L₀ (Fano.block k s) = 9+k ∧
    ¬projects (Fano.block k s) (parity (Fin (9+k))) := by sorry

theorem fano_five :
    ∃ g : Cube (Fano.Bits 1) → Bool, ¬projects g (parity (Fin 10)) ∧
      ∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ),0 ≤ ε → ε < 1/2 →
        Q (xorFn f g) ε = Q f ε + 5 := by sorry

theorem block_substitution {f : Cube A → Bool} {g : Cube B → Bool} (hf : td f = L₀ f)
    (hg : td g = L₀ g) {ε : ℝ} (p : 0 ≤ ε) (k : ε < 1/2) :
    td (blockCompose f g) = td f*td g ∧ L₀ (blockCompose f g) = td f*td g ∧
    L (blockCompose f g) ε = td f*td g ∧ Q (blockCompose f g) ε = (td f*td g+1)/2 := by sorry

theorem multiplicative_blocks (g : Cube B → Bool) (c : ℕ) (h : ∃ x y,g x ≠ g y) :
    ((∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ),0 ≤ ε → ε < 1/2 →
      Q (blockCompose f g) ε = c*Q f ε) ↔ c = 1 ∧ literal g) ∧
    ((∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ),0 ≤ ε → ε < 1/2 →
      L (blockCompose f g) ε = c*L f ε) ↔ c = 1 ∧ literal g) := by sorry

theorem fourier_ball (p : Vec (Cube A)) (t : ℕ) :
    (FourierBound p t 1 ↔ bitElement p t) ∧ (FourierBound p t 1 ↔ element p t) ∧
    (FourierBound p t 1 ↔ celement p t) := by sorry

theorem fourier_maximum (A : Type) [Fintype A] (q : ℕ) (hq : Fintype.card A ≤ 2*q) :
    ∃ E : ℝ,IsGreatest (Set.range (fun f : Cube A → Bool => error f q)) E ∧
      0 ≤ E ∧ E < 1/2 ∧
      IsGreatest {r : ℝ | ∃ p : Vec (Cube A),(∀ x,|p x| ≤ 1) ∧ fcbNorm p (2*q) = r}
        (1/(1-2*E)) := by sorry

theorem two_bit_norm :
    IsGreatest {r : ℝ | ∃ p : Vec (Cube Bool),(∀ x,|p x| ≤ 1) ∧ fcbNorm p 2 = r}
      (5/4) := by sorry

theorem single_point [Nonempty A] (y : Cube A) :
    error (fun x => decide (x = y)) (Fintype.card A-1) =
      1/(1+((2:ℝ)^Fintype.card A-1)^2) := by sorry

theorem parallel_squares (f : Cube A → Bool) (ε : ℝ) (q : ℕ) (p : Vec (Cube A)) :
    (cparallel f ε q ↔ parallel f ε q) ∧ (complexSquares p q ↔ squares p q) ∧
    (parallel f ε q → decision f ε q) ∧ (decision f ε q → relaxed f ε q) ∧
    sosError f q ≤ error f q ∧ error f q ≤ parallelError f q := by sorry

theorem sos_asymptotic {ε₀ : ℝ} (he : 0 < ε₀) (he' : ε₀ < 1/10) :
    ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,4 ∣ n → ∀ ε : ℝ,0 < ε → ε ≤ ε₀ →
      ∃ q,IsGreatest (restrictedCosts n ε) q ∧
        (n:ℝ)/2+c*min (n:ℝ) (√(n*log (1/ε))) ≤ q ∧
        (q:ℝ) ≤ n/2+2*min (n:ℝ) (√(n*log (1/ε))) := by sorry

theorem code_errors [DecidableEq A] {D : Finset (Finset A)} (h : Code.lin D) (hd : 1 < #D)
    (r : ℕ) :
    let m : ℝ := Code.missing D r
    let d : ℝ := #D
    m/(m+(d-m)*(d-1)) ≤ sosError (test D) r ∧
    sosError (test D) r ≤ error (test D) r ∧
    error (test D) r ≤ parallelError (test D) r ∧
    parallelError (test D) r ≤ m^2/(m^2+(d-m)^2) := by sorry

theorem one_missing [DecidableEq A] {D : Finset (Finset A)} {r : ℕ} (h : Code.lin D) (hd : 1 < #D)
    (hm : Code.missing D r = 1) :
    let e := 1/(1+(#D-1:ℝ)^2)
    sosError (test D) r = e ∧ error (test D) r = e ∧ parallelError (test D) r = e := by sorry

theorem code_radius [DecidableEq A] {D : Finset (Finset A)} (h : Code.lin D) :
    let k := Fintype.card A - Code.radius D
    sosCost (test D) = k ∧ Q (test D) 0 = k ∧ parallelCost (test D) = k := by sorry

theorem and_parities {I : Type} [Fintype I] [DecidableEq I] {n : I → ℕ} (hn : ∀ i,0 < n i) :
    sosCost (Blocks.andParity n) = Blocks.cost n ∧ Q (Blocks.andParity n) 0 = Blocks.cost n ∧
    parallelCost (Blocks.andParity n) = Blocks.cost n := by sorry

theorem and_odd_parities {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {n : I → ℕ} (ho : ∀ i,n i % 2 = 1) :
    let q := Blocks.cost n - 1
    let e := 1/(1+((2:ℝ)^Fintype.card I-1)^2)
    sosError (Blocks.andParity n) q = e ∧ error (Blocks.andParity n) q = e ∧
    parallelError (Blocks.andParity n) q = e := by sorry

theorem sharp_code_gap {a b q r : ℕ} (u : 0 < a) (l : q < a) (v : 2*b ≤ q) (e : r+b = q)
    (p₁ : 0 < tail a r) (p₂ : tail a r ≤ 1/2) (y : 16*a*tail a q ≤ tail a r^2) :
    ∃ E : Finset (Finset (Fin a)), #E ≤ a ∧
      sos (xorFn (test E) (parity (Fin (2*b)))) q ∧
      tail a r^2/(32*a:ℝ) ≤ error (xorFn (test E) (parity (Fin (2*b)))) q ∧
      error (xorFn (test E) (parity (Fin (2*b)))) q ≤ tail a r^2/(tail a r^2+(1-tail a r)^2) := by sorry

end ParityComposition
