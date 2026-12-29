module
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical Real Filter Topology

variable {X : Type} [Fintype X]

def dist (g h : Perm X) : ℝ := (hammingDist g h : ℝ) / Fintype.card X

def conj (A T : Perm X) (n : ℕ) := T^n * A * (T^n)⁻¹

def error (A T : Perm X) (n : ℕ) := dist (conj A T n * A) (A * conj A T n)

def RateSet (q : ℤ) (δ : ℝ) : Set ℝ :=
  {b | ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (A T : Perm Y),
    dist (T*A) (A^q*T) ≤ δ ∧
    ∀ C S : Perm Y, S*C = C^q*S → b ≤ dist A C + dist T S}

def SR (q : ℤ) (δ : ℝ) := sSup (RateSet q δ)

inductive Letter | up | down | plus | minus deriving DecidableEq
open Letter

def rev : Letter → Letter
  | up => down | down => up | plus => minus | minus => plus

abbrev Word := List Letter
def Reduced (w : Word) := w.IsChain (fun x y => rev x ≠ y)

variable {G : Type} [Group G]
def val (A T : G) : Letter → G
  | up => T | down => T⁻¹ | plus => A | minus => A⁻¹

def read (A T : G) (w : Word) := (w.map (val A T)).prod

def Null (q : ℤ) (w : Word) := ∀ (H : Type) [Group H] (A T : H),
    T*A=A^q*T → read A T w = 1

def WSet (q : ℤ) (δ : ℝ) : Set ℝ :=
  {b | ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (A T : Perm Y) (w : Word),
    dist (T*A) (A^q*T) ≤ δ ∧ w ≠ [] ∧ Reduced w ∧ Null q w ∧
    b = dist (read A T w) 1 / w.length}

def W (q : ℤ) (δ : ℝ) := sSup (WSet q δ)

theorem witness (q : ℤ) (hq : 2 ≤ q.natAbs) (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (A T : Perm Y),
      dist (T*A) (A^q*T) ≤ (q.natAbs:ℝ) / ((q.natAbs:ℝ)^n-1) ∧ error A T n = 1 := by
  sorry

theorem logarithmic (q : ℤ) (hq : 2 ≤ q.natAbs) (b : ℝ) (hb : b < log q.natAbs/4) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), b ≤ log (1/δ) * SR q δ := by
  sorry

theorem noPolynomial (q : ℤ) (hq : 2 ≤ q.natAbs) (α C : ℝ) (ha : 0 < α) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), C * δ^α < SR q δ := by
  sorry

theorem comparison (q : ℤ) {δ : ℝ} (hd : 0 ≤ δ) : W q δ ≤ SR q δ := by
  sorry

theorem optimal (q : ℤ) (hq : 2 ≤ q.natAbs) :
    Tendsto (fun δ : ℝ => log (1/δ) * W q δ) (𝓝[>] 0) (𝓝 (log q.natAbs/4)) := by
  sorry

end BSStability
