module

public import Mathlib.Basic.Complex.Basic

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype

/-! Product success scores at a fixed query rate. -/
@[expose] public section
noncomputable section
/-- Use one named proof for the numeral 2 in definitions across modules. -/
theorem DirectProduct.twoAtLeastTwo : Nat.AtLeastTwo (1 + 1) := by infer_instance

namespace DirectProduct
open Finset
open scoped Classical

abbrev Word (X : Type) (n : ℕ) := Fin n → X
abbrev Games (X : Type) := ∀ n : ℕ, Set (Word X n → ℝ)
abbrev Bounds := ℕ → Set ℝ

variable {X : Type} [Fintype X] {m n : ℕ}

def join (f : Word X m → ℝ) (g : Word X n → ℝ) (x : Word X (m+n)) :=
  f (x ∘ Fin.castAdd n) * g (x ∘ Fin.natAdd m)

def mix {I : Type} [Fintype I] (f : I → Word X n → ℝ) (x : Word X n) :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, f i x

structure Closed (G : Games X) : Prop where
  bounded : ∀ {n} {f}, f ∈ G n → ∀ x, 0 ≤ f x ∧ f x ≤ 1
  base : ∃ ρ : ℝ, 0 < ρ ∧ ∀ n, ∃ f ∈ G n, ∀ x, ρ^n ≤ f x
  product : ∀ {m n f g}, f ∈ G m → g ∈ G n → join f g ∈ G (m+n)
  shuffle : ∀ {n f}, f ∈ G n → ∀ e : Equiv.Perm (Fin n), (fun x => f (x ∘ e)) ∈ G n
  uniform : ∀ {n} (I : Type) [Fintype I] [Nonempty I] (f : I → Word X n → ℝ),
    (∀ i, f i ∈ G n) → mix f ∈ G n

def law (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ (∑ x,p x) = 1

def payoff (p : X → ℝ) (f : Word X n → ℝ) := ∑ x : Word X n, (∏ i,p (x i))*f x

def prior (G : Games X) (p : X → ℝ) : Bounds :=
  fun n => {a | ∃ f ∈ G n, a ≤ payoff p f}

def worst (G : Games X) : Bounds := fun n => {a | ∃ f ∈ G n, ∀ x,a ≤ f x}

def rate (B : Bounds) : ℝ := sSup {a : ℝ | 0 ≤ a ∧ ∃ n : ℕ, 0 < n ∧ a^n ∈ B n}

def root (B : Bounds) (n : ℕ) := (sSup (B n)) ^ ((n:ℝ)⁻¹)

end DirectProduct

namespace DirectProduct

open Finset
open scoped Classical

abbrev Vec (W : Type) := W → ℝ
abbrev Cube (A : Type) := A → Bool

def dot {W : Type} [Fintype W] (a b : Vec W) := ∑ i,a i*b i

structure Gate (W : Type) [Fintype W] where
  act : Vec W →ₗ[ℝ] Vec W
  preserve : ∀ u v,dot (act u) (act v) = dot u v

def phase {A : Type} (x : Cube A) : Option A → ℝ
  | none => 1
  | some i => if x i then -1 else 1

inductive Pure (A W : Type) [Fintype W] : ℕ → (Cube A → Vec W) → Prop
  | start (a : Vec W) (ha : dot a a = 1) : Pure A W 0 (fun _ => a)
  | free {q v} (h : Pure A W q v) (G : Gate W) : Pure A W q (fun x => G.act (v x))
  | query {q v} (h : Pure A W q v) (p : W → Option A) :
      Pure A W (q+1) (fun x j => phase x (p j)*v x j)

variable {X Y A W : Type} {n : ℕ}

def input (enc : X → Cube A) (x : Word X n) : Cube (Fin n × A) := fun j => enc (x j.1) j.2

def success [Fintype W] (enc : X → Cube A) (R : X → Y → Prop)
    (v : Cube (Fin n × A) → Vec W) (o : W → Word Y n) (x : Word X n) :=
  ∑ w,if ∀ i,R (x i) (o w i) then (v (input enc x) w)^2 else 0

inductive Search (enc : X → Cube A) (R : X → Y → Prop) (n q : ℕ) :
    (Word X n → ℝ) → Prop
  | pure (W : Type) [Fintype W] (t : ℕ) (ht : t ≤ q) (v : Cube (Fin n × A) → Vec W)
      (hv : Pure (Fin n × A) W t v) (o : W → Word Y n) : Search enc R n q (success enc R v o)
  | random (I : Type) [Fintype I] [Nonempty I] (f : I → Word X n → ℝ)
      (h : ∀ i,Search enc R n q (f i)) : Search enc R n q (mix f)

def tasks (enc : X → Cube A) (R : X → Y → Prop) (r : ℝ) : Games X :=
  fun n => {f | Search enc R n ⌊r*n⌋₊ f}

end DirectProduct

namespace DirectProduct

open Finset
open scoped Classical

abbrev Kernel (X : Type) := X → X → ℝ
abbrev MetricForm (X : Type) := Kernel X →ₗ[ℝ] ℝ

variable {X Y A : Type} [Fintype X]

def ray (v : Vec X) : Kernel X := fun x y => v x*v y

def toggle (enc : X → Cube A) (i : A) (v : Vec X) (x : X) :=
  phase (enc x) (some i) * v x

def accepted (R : X → Y → Prop) (p : Vec X) (a : Y) (v : Vec X) :=
  ∑ x, if R x a then p x * (v x)^2 else 0

def valid (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (z : ℝ) (P : MetricForm X) :=
  (∀ a v, accepted R p a v ≤ P (ray v)) ∧
  ∀ i v,z^2 * P (ray (toggle enc i v)) ≤ P (ray v)

def value (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (z : ℝ) :=
  sInf {c | ∃ P,valid enc R p z P ∧ c = P 1}

end DirectProduct

namespace DirectProduct

open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X]

def alberti (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (a : ℝ) :=
  sSup {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = (Real.log a - Real.log (value enc R p z)) / (-2 * Real.log z)}

def maxCost (enc : X → Cube A) (R : X → Y → Prop) (a : ℝ) :=
  sSup {c | ∃ p,law p ∧ c = alberti enc R p a}

def meanCost (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (a : ℝ) (n : ℕ) :=
  (↑(sInf {t : ℕ | ∃ f,Search enc R n t f ∧ a^n ≤ payoff p f}) : ℝ) / n

def sureCost (enc : X → Cube A) (R : X → Y → Prop) (a : ℝ) (n : ℕ) :=
  (↑(sInf {t : ℕ | ∃ f,Search enc R n t f ∧ ∀ x,a^n ≤ f x}) : ℝ) / n

end DirectProduct

namespace DirectProduct

open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X]

def signed (p F : Vec X) : Vec X := fun x => p x * F x

def cohValid (enc : X → Cube A) (τ : Vec X) (z : ℝ) (P : MetricForm X) :=
  (∀ v,(dot τ v)^2 ≤ P (ray v)) ∧ ∀ i v,z^2 * P (ray (toggle enc i v)) ≤ P (ray v)

def cohValue (enc : X → Cube A) (τ : Vec X) (z : ℝ) :=
  sInf {c | ∃ P,cohValid enc τ z P ∧ c = P 1}

def biasRate (enc : X → Cube A) (τ : Vec X) (r : ℝ) :=
  sInf {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-r) * Real.sqrt (cohValue enc τ z)}

def Interfere (enc : X → Cube A) (n q : ℕ) (f : Word X n → ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (u v : Cube (Fin n × A) → Vec W),
    Pure (Fin n × A) W q u ∧ Pure (Fin n × A) W q v ∧
    ∀ x,f x = dot (u (input enc x)) (v (input enc x))

attribute [local instance] DirectProduct.twoAtLeastTwo in
def priorBias (enc : X → Cube A) (τ : Vec X) (r : ℝ) : Bounds :=
  fun n => {a | ∃ f,Interfere enc n ⌈r*n/2⌉₊ f ∧ a ≤ payoff τ f}

attribute [local instance] DirectProduct.twoAtLeastTwo in
def worstBias (enc : X → Cube A) (F : Vec X) (r : ℝ) : Bounds :=
  fun n => {a | ∃ f,Interfere enc n ⌈r*n/2⌉₊ f ∧ ∀ x,a ≤ (∏ i,F (x i))*f x}

def uniformLaw (X : Type) [Fintype X] : Vec X := fun _ => (Fintype.card X : ℝ)⁻¹

def inputSymmetry (enc : X → Cube A) (F : Vec X) (σ : Equiv.Perm X) :=
  (∃ c : ℝ,c*c = 1 ∧ ∀ x,F (σ x) = c * F x) ∧
  ∀ i : A, ∃ j : A,∃ b : ℝ,b*b = 1 ∧ ∀ x,phase (enc (σ x)) (some i) = b * phase (enc x) (some j)

def symmetric (enc : X → Cube A) (F : Vec X) :=
  ∀ x y,∃ σ : Equiv.Perm X, inputSymmetry enc F σ ∧ σ x = y

def Decision (enc : X → Cube A) (n q : ℕ) (f : Word X n → ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (u : Cube (Fin n × A) → Vec W) (o : W → ℝ),
    Pure (Fin n × A) W q u ∧ (∀ i,o i*o i=1) ∧
    ∀ x,f x = ∑ i,o i*(u (input enc x) i)^2

end DirectProduct

namespace DirectProduct.Layers
open Finset Filter Topology
open scoped Classical
variable {n h : ℕ} {X A : Type} [Fintype X]
abbrev Label (n h : ℕ) := Bool × {s : Finset (Fin n) // s.card=h}

def target (x : Label n h) : ℝ := if x.1 then -1 else 1

def tone (i : Fin n) (x : Label n h) : ℝ := if i ∈ x.2.val then -1 else 1

def code (x : Label n h) : Cube (Fin n) :=
  fun i => if i ∈ x.2.val then !x.1 else x.1

attribute [local instance] DirectProduct.twoAtLeastTwo in
def ratio (b j : ℕ) : ℝ := b / ((b:ℝ)+2*j)

def step (z u t : ℝ) := z * (u+z*t)/(1+u*z*t)

def responseAt (b : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | j+1 => step z (ratio b (j+1)) (responseAt b z j)

abbrev End (X : Type) := Vec X →ₗ[ℝ] Vec X

def self (A : End X) := ∀ u v, dot (A u) v = dot u (A v)
def diag {X : Type} (f : Vec X) : Vec X →ₗ[ℝ] Vec X where
  toFun := fun g x => f x * g x
  map_add' u v := by ext; simp [mul_add]
  map_smul' c u := by ext; simp [mul_left_comm]

def layerRate (n h : ℕ) (r : ℝ) := biasRate code (signed (uniformLaw (Label n h)) target) r

attribute [local instance] DirectProduct.twoAtLeastTwo in
def admissible {X A : Type} [Fintype X] (enc : X → Cube A) (F : Vec X) (H : End X) :=
  self H ∧ (∀ v,H (diag F v) = -diag F (H v)) ∧
  ∀ i v, dot (H v) v - dot (H (toggle enc i v)) (toggle enc i v) ≤ 2*dot v v

def signedAdv {X A : Type} [Fintype X] (enc : X → Cube A) (F : Vec X) :=
  sSup {a : ℝ | ∃ H, admissible enc F H ∧ ∃ v, 0 < dot v v ∧ a * dot v v = dot (H v) v}

end DirectProduct.Layers

namespace DirectProduct

open Finset
open scoped Classical
variable {A W : Type} [Fintype W]

/-- Real part of the Hermitian product. Its diagonal is the squared norm. -/
def overlap (u v : W → ℂ) : ℝ :=
  ∑ i, ((u i).re * (v i).re + (u i).im * (v i).im)

structure UnitaryGate (W : Type) [Fintype W] where
  act : (W → ℂ) →ₗ[ℂ] (W → ℂ)
  preserve : ∀ u v, overlap (act u) (act v) = overlap u v

inductive ComplexRun (A W : Type) [Fintype W] :
    ℕ → (Cube A → W → ℂ) → Prop
  | start (v : W → ℂ) (hv : overlap v v = 1) : ComplexRun A W 0 (fun _ => v)
  | free {q v} (h : ComplexRun A W q v) (U : UnitaryGate W) :
      ComplexRun A W q (fun x => U.act (v x))
  | query {q v} (h : ComplexRun A W q v) (p : W → Option A) :
      ComplexRun A W (q+1) (fun x w => (phase x (p w) : ℂ) * v x w)


variable {X Y : Type} {n q : ℕ}

def weight (z : ℂ) := z.re^2 + z.im^2

def complexSuccess (enc : X → Cube A) (R : X → Y → Prop)
    (v : Cube (Fin n × A) → W → ℂ) (o : W → Word Y n) (x : Word X n) :=
  ∑ w,if ∀ i,R (x i) (o w i) then weight (v (input enc x) w) else 0

def ComplexDecision (enc : X → Cube A) (n q : ℕ) (f : Word X n → ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (u : Cube (Fin n × A) → W → ℂ) (o : W → ℝ),
    ComplexRun (Fin n × A) W q u ∧ (∀ i,o i*o i=1) ∧
    ∀ x,f x = ∑ i,o i*weight (u (input enc x) i)

end DirectProduct

namespace DirectProduct.Hermitian
open Layers
open Finset hiding diag
variable {X Y A : Type} [Fintype X]

abbrev Operator (X : Type) := (X → ℂ) →ₗ[ℂ] (X → ℂ)

def mult (F : Vec X) (v : X → ℂ) := fun x => (F x:ℂ)*v x

def flipAt (enc : X → Cube A) (i : A) := mult (fun x => phase (enc x) (some i))

attribute [local instance] DirectProduct.twoAtLeastTwo in
def feasible (enc : X → Cube A) (F : Vec X) (H : Operator X) :=
  (∀ u v,overlap (H u) v = overlap u (H v)) ∧ (∀ v,H (mult F v) = -mult F (H v)) ∧
  ∀ i v,overlap (H v) v - overlap (H (flipAt enc i v)) (flipAt enc i v) ≤ 2*overlap v v

def bound (enc : X → Cube A) (F : Vec X) :=
  sSup {a : ℝ | ∃ H, feasible enc F H ∧ ∃ v, 0 < overlap v v ∧ a * overlap v v = overlap (H v) v}

open scoped Classical

abbrev Form (X : Type) := (X → X → ℂ) →ₗ[ℝ] ℝ

def projector (u : X → ℂ) : X → X → ℂ :=
  fun i j => ⟨(u i).re*(u j).re + (u i).im*(u j).im,(u i).im*(u j).re - (u i).re*(u j).im⟩

def contractive (enc : X → Cube A) (z : ℝ) (P : Form X) :=
  ∀ i v,z^2 * P (projector (flipAt enc i v)) ≤ P (projector v)

def searchPrice (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (z : ℝ) :=
  sInf {c | ∃ P,contractive enc z P ∧ c = P 1 ∧
    ∀ a v,(∑ x,if R x a then p x * weight (v x) else 0) ≤ P (projector v)}

def xorPrice (enc : X → Cube A) (τ : Vec X) (z : ℝ) :=
  sInf {c | ∃ P,contractive enc z P ∧ c = P 1 ∧
    ∀ v,weight (∑ x,(τ x:ℂ) * v x) ≤ P (projector v)}

end DirectProduct.Hermitian

namespace DirectProduct
open Finset Filter Topology
open scoped Classical

def Clock.third (n : ℕ) := (n:ℝ)^((1:ℝ)/3)

open Clock
variable {X A : Type}

attribute [local instance] DirectProduct.twoAtLeastTwo in
def budgets (enc : X → Cube A) (F : Vec X) (ε : ℝ) (k : ℕ) : Set ℕ :=
  {q | ∃ f,Decision enc k q f ∧ ∀ w,1-2*ε ≤ (∏ i,F (w i))*f w}

attribute [local instance] DirectProduct.twoAtLeastTwo in
def cubicCost (enc : X → Cube A) (F : Vec X) (D : ℝ) :=
  ∃ ε₀ : ℝ,0 < ε₀ ∧ ∀ ε : ℝ,0 < ε → ε < ε₀ → ∃ c C : ℝ,0 < c ∧ 0 < C ∧
    ∀ᶠ k in atTop,∃ q,IsLeast (budgets enc F ε k) q ∧
      D*k/2 + c*third k ≤ q ∧ (q:ℝ) ≤ D*k/2 + C*third k

namespace Majority
variable {n : ℕ}

def bits (x : Cube (Fin n)) := univ.filter (fun i => x i = true)

def sign (x : Cube (Fin n)) : ℝ := if (bits x).card ≤ n/2 then 1 else -1

end Majority
end DirectProduct

namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X Y A : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem hard_distribution (G : Games X) (h : Closed G) :
    ∃ p,law p ∧ rate (prior G p) = rate (worst G) ∧
      ∀ p',law p' → rate (worst G) ≤ rate (prior G p') := by sorry

theorem search_limit (enc : X → Cube A) {R : X → Y → Prop}
    (valid : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (root (worst (tasks enc R r))) atTop (𝓝 (rate (worst (tasks enc R r)))) ∧
    ∀ p,law p → Tendsto (root (prior (tasks enc R r) p)) atTop
      (𝓝 (rate (prior (tasks enc R r) p))) := by sorry

theorem marginal_min (enc : X → Cube A) {R : X → Y → Prop}
    (valid : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p,law p ∧ rate (prior (tasks enc R r) p) = rate (worst (tasks enc R r)) ∧
      ∀ p',law p' → rate (worst (tasks enc R r)) ≤ rate (prior (tasks enc R r) p') := by sorry

variable [Fintype A]

theorem search_formula (enc : X → Cube A) {R : X → Y → Prop}
    (ok : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) {p : Vec X} (hp : law p) :
    Tendsto (root (prior (tasks enc R r) p)) atTop
      (𝓝 (sInf {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-2*r) * value enc R p z})) := by sorry

theorem search_minimum (enc : X → Cube A) {R : X → Y → Prop}
    (ok : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) :
    IsLeast {d | ∃ p,law p ∧ d = sInf {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-2*r) * value enc R p z}}
      (rate (worst (tasks enc R r))) := by sorry

theorem inverse_formula {enc : X → Cube A} {R : X → Y → Prop} (he : Function.Injective enc)
    (ok : ∀ x,∃ y,R x y) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∀ p,law p → Tendsto (meanCost enc R p a) atTop (𝓝 (alberti enc R p a))) ∧
    Tendsto (sureCost enc R a) atTop (𝓝 (maxCost enc R a)) := by sorry

theorem xor_distributional (enc : X → Cube A) {F : Vec X} (hF : ∀ x,F x*F x=1)
    {r : ℝ} (hr : 0 ≤ r) {p : Vec X} (hp : law p) :
    Tendsto (root (priorBias enc (signed p F) r)) atTop (𝓝 (biasRate enc (signed p F) r)) := by sorry

theorem xor_transitive {enc : X → Cube A} {F : Vec X} (hF : ∀ x,F x*F x=1)
    (hs : symmetric enc F) {r : ℝ} (hr : 0 ≤ r) :
    worstBias enc F r = priorBias enc (signed (uniformLaw X) F) r ∧
    Tendsto (root (worstBias enc F r)) atTop
      (𝓝 (biasRate enc (signed (uniformLaw X) F) r)) := by sorry

omit [Fintype X] [Nonempty X] in
theorem signed_measurement {enc : X → Cube A} {n t : ℕ} {f : Word X n → ℝ} :
    Interfere enc n t f ↔ Decision enc n t f := by sorry

omit [Nonempty X] [Fintype Y] [Fintype A] in
theorem restrict_support (enc : X → Cube A) (R : X → Y → Prop)
    {p : Vec X} (hp : law p) (F : Vec X) {z : ℝ} (hz : z^2 ≤ 1) :
    value enc R p z =
      value (fun x : {x // 0 < p x} => enc x) (fun x a => R x a) (fun x => p x) z ∧
    cohValue enc (signed p F) z = cohValue (fun x : {x // 0 < p x} => enc x)
      (fun x => signed p F x) z := by sorry

open Layers

theorem complementary_price {n h b : ℕ} (hn : b+2*h=n) (hb : 0 < b)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    Function.Injective (code (n:=n) (h:=h)) ∧
    Real.sqrt (cohValue code (signed (uniformLaw (Label n h)) target) z) = responseAt b z h := by sorry

theorem complementary_adversary {n h b : ℕ} (hn : b+2*h=n) (hb : 0 < b) :
    signedAdv (code (n:=n) (h:=h)) target = ((n:ℝ)+1)/(b+1) := by sorry

theorem complementary_xor {n h b : ℕ} (hn : b+2*h=n) (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (root (worstBias (code (n:=n) (h:=h)) target r)) atTop (𝓝 (layerRate n h r)) ∧
    (r < 1 → layerRate n h r = 0) ∧ (r = 1 → layerRate n h r = (b:ℝ)/n) ∧
    (layerRate n h r = 1 ↔ signedAdv (code (n:=n) (h:=h)) target ≤ r) := by sorry

omit [Fintype A] in
theorem subcritical_xor {enc : X → Cube A} {F : Vec X} (hf : ∀ i,F i*F i=1)
    {r : ℝ} (hr : 0 ≤ r) (hlt : r < signedAdv enc F) :
    ∃ c : ℝ,0 < c ∧ c < 1 ∧ ∀ᶠ n in atTop, ∀ a ∈ worstBias enc F r n, a ≤ c^n := by sorry

theorem critical_xor {enc : X → Cube A} {F : Vec X} (hi : Function.Injective enc) (hf : ∀ i,F i*F i=1) :
    ∃ B : ℝ,0 < B ∧ ∀ᶠ n in atTop,
      Real.exp (-B*Clock.third n) ∈ worstBias enc F (signedAdv enc F) n := by sorry

theorem supercritical_xor {enc : X → Cube A} {F : Vec X} (hi : Function.Injective enc)
    (hf : ∀ i,F i*F i=1) {r : ℝ} (hr : signedAdv enc F < r) :
    Tendsto (fun n => sSup (worstBias enc F r n)) atTop (𝓝 1) := by sorry

theorem amortized_xor {enc : X → Cube A} {F : Vec X} (hi : Function.Injective enc)
    (hf : ∀ i,F i*F i=1) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ k in atTop,∃ q,IsLeast (budgets enc F ε k) q ∧
      (q:ℝ) ≤ signedAdv enc F * k/2 + C*Clock.third k := by sorry

theorem complementary_cost {n h b : ℕ} (hn : b+2*h=n) (hb : 0 < b) (hh : 0 < h) :
    cubicCost (code (n:=n) (h:=h)) target (((n:ℝ)+1)/(b+1)) := by sorry

theorem majority_cost {n h : ℕ} (hn : 2*h+1=n) (hh : 0 < h) :
    cubicCost (id : Cube (Fin n) → Cube (Fin n)) Majority.sign ((n+1:ℝ)/2) := by sorry

theorem majority_adversary {n h : ℕ} (hn : 2*h+1=n) (hh : 0 < h) :
    signedAdv (id : Cube (Fin n) → Cube (Fin n)) Majority.sign = (n+1:ℝ)/2 := by sorry

omit [Fintype X] [Nonempty X] [Fintype A] [Fintype Y] [Nonempty Y] in
theorem complex_search {enc : X → Cube A} {R : X → Y → Prop} {n q : ℕ} {f : Word X n → ℝ} :
    Search enc R n q f ↔ ∃ (I : Type) (_ : Fintype I) (v : Cube (Fin n × A) → I → ℂ)
      (o : I → Word Y n),ComplexRun (Fin n × A) I q v ∧ f = complexSuccess enc R v o := by sorry

omit [Fintype X] [Nonempty X] [Fintype A] in
theorem complex_decision {enc : X → Cube A} {n q : ℕ} {f : Word X n → ℝ} :
    ComplexDecision enc n q f ↔ Decision enc n q f := by sorry

omit [Nonempty X] [Fintype A] in
theorem complex_adversary (enc : X → Cube A) (F : Vec X) :
    Hermitian.bound enc F = signedAdv enc F := by sorry

omit [Nonempty X] [Fintype A] [Fintype Y] [Nonempty Y] in
theorem complex_prices (enc : X → Cube A) (R : X → Y → Prop) (p τ : Vec X) (z : ℝ) :
    Hermitian.searchPrice enc R p z = value enc R p z ∧
    Hermitian.xorPrice enc τ z = cohValue enc τ z := by sorry

end DirectProduct
