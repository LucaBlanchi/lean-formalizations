module
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

/-! Real phase queries with arbitrary mutually orthogonal active address
subspaces. The unassigned subspace is the idle part of a query. -/
@[expose] public section
noncomputable section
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

end ParityComposition
