module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
open Real Set Function Filter
namespace SpectralRadii

abbrev Bits := ℕ → Bool
noncomputable def green (a : Bits → ℕ → ℝ) (x : Bits) (t : ℝ) :=
  ∑' n : ℕ, a x n * t^n

abbrev Words := Bits → (l : ℕ) → Finset (Fin l → Fin 65)

noncomputable def counts (W : Words) (x : Bits) (l : ℕ) : ℝ := (W x l).card

abbrev Window (d : ℝ) := Icc (1/(4*√d)) (10/√d)
abbrev Domain (d : ℝ) := Icc (1/(8*√d)) (10/√d)

def Minimum (a : Bits → ℕ → ℝ) (d c : ℝ) (B : ℝ → ℝ) (m : Bits → ℝ) : Prop :=
  ∀ x, IsLeast {y | ∃ w ∈ Window d, ∃ t ∈ Domain d,
    t * green a x t = w ∧ y = B w + c/t} (m x)

abbrev Letter := Fin 65

/-- The alphabet has positive size. -/
theorem letterCount : NeZero 65 := ⟨by decide⟩


abbrev Color := Fin 5
def place (i : Color) : Letter := (2 : Letter) ^ i.val

namespace Code
def digit (t : Option Color) (b : Bool) : Color :=
  if t = some 2 then (if b then 3 else 4)
  else if t = some 3 then (if b then 2 else 4)
  else if b then 2 else 3

def tailWord : List Bool → List Color
  | [] => []
  | b::bs => digit (tailWord bs).head? b :: tailWord bs

def marker : ℕ → List Color
  | 0 => []
  | q+1 => 0::1::marker q

def word (q : ℕ) (b : List Bool) := marker q ++ tailWord b

structure Levels where
  N : ℕ
  q : ℕ → ℕ
  pos : ∀ k, 0 < q k
  bound : ∀ k, 8*q k ≤ N + k

end Code

section
variable {P : Type*} [Group P]

def disp (s : Letter → P) (w : List Letter) := (w.map s).prod

def traceAt (s : Letter → P) (u : Letter) (p : P) : List Letter → List P
  | [] => []
  | i :: w => if i = u then p :: traceAt s u p w else traceAt s u (p * s i) w

def Reduced (s : Letter → P) (w : List Letter) : Prop :=
  (∀ i ∈ w, s i ≠ 1) ∧ w.IsChain (· ≠ ·)

structure TreeMarking (s : Letter → P) : Prop where
  invol : ∀ i, s i * s i = 1
  unique : ∀ a b, Reduced s a → Reduced s b → disp s a = disp s b → a = b

def edge (E : Set P) (x y : P) := x⁻¹*y ∈ E ∨ y⁻¹*x ∈ E

end

section
variable {X : Type*}
inductive Erases (R : X → X → Prop) : List X → Prop
  | empty : Erases R []
  | cancel (a b c : List X) (x : X) (h : ∀ y ∈ b, R x y)
      (rest : Erases R (a ++ b ++ c)) : Erases R (a ++ x :: (b ++ x :: c))

end

section
variable {P : Type} [Group P]
structure Columns (P : Type) [Group P] where
  allowed : Set Letter
  s : Letter → Letter → P
  u : Letter → Letter
  idle : ∀ j, s j (u j) = 1
  tree : ∀ j, TreeMarking (s j)

namespace Columns
open List
variable (C : Columns P)

def closes (D : Set P) (w : List Letter) : Prop :=
  (∀ i ∈ w, i ∈ C.allowed) ∧ (∀ j, disp (C.s j) w = 1) ∧
  ∀ j, Erases (edge D) (traceAt (C.s j) (C.u j) 1 w)

noncomputable def words (E : Bits → Set P) : Words := by
  classical
  exact fun x l => Finset.univ.filter fun w : Fin l → Letter => C.closes (E x) (ofFn w)

attribute [local instance] SpectralRadii.letterCount in
def Isolated (a : List Letter) : Prop :=
  C.u 0 ∈ C.allowed ∧ (∀ i ∈ a, i ∈ C.allowed) ∧ Reduced (C.s 0) a ∧
  ∀ j, (C.s j = C.s 0 ∧ C.u j = C.u 0) ∨
    (C.s j (C.u 0) = 1 ∧ C.u 0 ≠ C.u j) ∨
    (∀ i ∈ a, C.s j i = 1 ∧ i ≠ C.u j)

noncomputable def series (D : Set P) (t : ℝ) :=
  ∑' l, ((C.words (fun _ => D) (fun _ => false) l).card : ℝ) * t^l

end Columns
end

def catalogue {P : Type} [Group P] (L : Code.Levels) (r : Color → P) : Set P :=
  {v | ∃ k, ∃ b : Fin (L.N + k - 2*L.q k) → Bool,
    ((Code.word (L.q k) (List.ofFn b)).map r).prod = v}

attribute [local instance] SpectralRadii.letterCount in
def layout {P : Type} [Group P] (cyclic : Bool) (C : Columns P) (r : Color → P) : Prop :=
  Injective r ∧ (∀ i, r i ≠ 1) ∧ C.allowed = (if cyclic then Set.univ else insert 32 (range place)) ∧
  ∀ j, let k := if cyclic then j else (0 : Letter)
       C.u j = 32-k ∧ (∀ i, C.s j (place i - k) = r i) ∧
       ∀ z, (∀ i, place i - k ≠ z) → C.s j z = 1

def chooseEdges {P : Type} (v : ℕ → P) (x : Bits) : Set P :=
  {g | ∃ i, x i = true ∧ v i = g}

noncomputable def tree (d : ℕ) : ℝ := 2 * Real.sqrt ((d : ℝ) - 1)

/-- Upper comparison in the return-word model. -/
theorem single_edge {P : Type} [Group P] (C : Columns P) {E : Set P} {v : P} {n : ℕ}
    (hv : ∀ j, ∃ a : List Letter, a.length = n ∧ Reduced (C.s j) a ∧ disp (C.s j) a = v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    0 ≤ C.series (insert v E) t - C.series E t ∧
    C.series (insert v E) t - C.series E t ≤ 20000 * t^(4*n+4) * (11/10:ℝ)^(4*n) := by
  sorry

/-- Lower comparison for every finite family of fresh edges. -/
theorem many_edges {P : Type} [Group P] (C : Columns P) {E D : Set P} {n : ℕ} (h : E ⊆ D) (V : Finset P)
    (fresh : ∀ v ∈ V, v ≠ 1 ∧ ¬ edge E 1 v ∧ edge D 1 v)
    (repr : ∀ v ∈ V, ∃ a : List Letter, a.length = n ∧ C.Isolated a ∧ disp (C.s 0) a = v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    V.card * t^(4*n+4) ≤ C.series D t - C.series E t := by
  sorry

/-- A nondegenerate interval for both concrete markings under the inverse minimum formula. -/
theorem interval (cyclic : Bool) (L : Code.Levels) {d c : ℝ} {B : ℝ → ℝ}
    (hd : 100000000 ≤ d) (hn : 100*log d ≤ L.N) (hc : 0 < c)
    (hb : ContinuousOn B (Window d)) :
    ∃ (P : Type) (_ : Group P) (C : Columns P) (r : Color → P) (v : ℕ → P),
      layout cyclic C r ∧ Injective v ∧ range v = catalogue L r ∧
      ∃ m, Minimum (counts (C.words (chooseEdges v))) d c B m ∧
        range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
        m (fun _ => false) < m (fun _ => true) := by
  sorry

/-- Passage from the two endpoint assertions to the full interval. -/
theorem full_interval {Y : ℕ → Set ℝ}
    (add : ∀ i j x y, x ∈ Y i → y ∈ Y j → x + y ∈ Y (i+j))
    (pad : ∀ i b : ℕ, ∀ x ∈ Y i, x + b ∈ Y (i+b))
    (free : ∀ j, 2 ≤ j → tree j ∈ Y j)
    (bounds : ∀ d, 2 ≤ d → Y d ⊆ Icc (tree d) d)
    (low : ∀ C : ℝ, 0 < C → ∀ᶠ d : ℕ in atTop, Icc (tree d) (tree d + C) ⊆ Y d)
    (high : ∃ D : ℕ, ∃ ε : ℝ, 0 < ε ∧ Icc ((D : ℝ)-ε) D ⊆ Y D) :
    ∀ᶠ d : ℕ in atTop, Y d = Icc (tree d) d := by
  sorry

namespace Walk
noncomputable section
open Classical Topology
variable {G I : Type} [Group G] [Fintype I]
def pReturn (S : I → G) (n : ℕ) : ℝ :=
  (Finset.univ.filter fun w : Fin n → I => ((List.ofFn w).map S).prod = 1).card /
    ((Fintype.card I : ℝ)^n)

def atDegree (d : ℕ) (x : ℝ) : Prop :=
  ∃ (G I : Type) (_ : Group G) (_ : Fintype I) (S : I → G), Infinite G ∧ Group.ResiduallyFinite G ∧
    Fintype.card I = d ∧ Injective S ∧ (∀ i, S i ≠ 1) ∧ (∀ i, (S i)⁻¹ = S i) ∧
    Subgroup.closure (range S) = ⊤ ∧
    Tendsto (fun n : ℕ => pReturn S (2*n) ^ (((2*n : ℕ) : ℝ)⁻¹)) atTop (𝓝 x)

/-- Symmetric markings, without requiring each letter to be an involution. -/
def symDegree (d : ℕ) (x : ℝ) : Prop :=
  ∃ (G I : Type) (_ : Group G) (_ : Fintype I) (S : I → G), Infinite G ∧ Group.ResiduallyFinite G ∧
    Fintype.card I = d ∧ Injective S ∧ (∀ i, S i ≠ 1) ∧ (∀ i, ∃ j, S i * S j = 1) ∧
    Subgroup.closure (range S) = ⊤ ∧
    Tendsto (fun n : ℕ => pReturn S (2*n) ^ (((2*n : ℕ) : ℝ)⁻¹)) atTop (nhds x)

end
end Walk
open Walk
/-- Kassabov and Pak, Open Problem 7.1. All sufficiently large degrees for every prescribed normalized radius. -/
theorem prescribed_radius (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ d : ℕ in atTop, atDegree d x := by
  sorry

/-- Uniform degree threshold on compact intervals strictly inside (0,1). -/
theorem compact_radii (l u : ℝ) (hl : 0 < l) (hu : u < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ Icc l u, atDegree d x := by
  sorry

/-- Theorem 1 away from two strips of width C/d, plus both endpoints. -/
theorem near_full_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      atDegree d (tree d / d) ∧ atDegree d 1 ∧
        ∀ x ∈ Icc ((tree d + C) / d) (1 - C / d), atDegree d x := by
  sorry

/-- Theorem 1. The entire interval in every sufficiently large degree,
with symmetric generating sets and the even-return definition of radius. -/
theorem fixed_degree_range :
    ∀ᶠ d : ℕ in atTop, {x : ℝ | symDegree d x} = Icc (tree d / d) 1 := by
  sorry

end SpectralRadii
