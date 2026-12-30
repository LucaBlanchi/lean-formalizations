module
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset Filter Topology MeasureTheory
open scoped ENNReal

abbrev F := ZMod 2
abbrev Bits (A : Type) := A → F
abbrev Form (A : Type) := Module.Dual F (Bits A)

variable {A X Y B W E P : Type}

section

def nonzero [Fintype A] (x : Bits A) : Finset A := univ.filter (fun i => x i ≠ 0)

def pairing [Fintype A] : Bits A →ₗ[F] Form A :=
  { toFun := fun v =>
      { toFun := fun z => ∑ i, v i * z i
        map_add' := by intros; simp [mul_add,sum_add_distrib]
        map_smul' := by intros; simp [mul_left_comm,Finset.mul_sum] }
    map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum] }

/-- In §2 X indexes the first code, W its checks, Y the second code,
and B the coefficients of the third. The form T is curried in order b,y,x. -/
structure System (X Y B W : Type) where
  H : Bits X →ₗ[F] Bits W
  Z : Submodule F (Bits Y)
  U : Submodule F (Bits Y)
  L : Submodule F (Bits B)
  V : Submodule F (Bits B)
  T : Bits B →ₗ[F] Bits Y →ₗ[F] Form X
  star : Bits B

def shape (i : A) : Bits A := fun j => if i = j then 1 else 0

namespace System

variable [Fintype W] (S : System X Y B W)

def check (b : Bits B) : S.Z × Bits W →ₗ[F] Form X :=
  (S.T b).comp (S.Z.subtype.comp (LinearMap.fst F _ _)) -
    (S.H.dualMap.comp pairing).comp (LinearMap.snd F _ _)

def solutions (b : Bits B) := LinearMap.ker (S.check b)

end System

def avg {A : Type} [Fintype A] (f : A → ℚ) : ℚ := (∑ x, f x) / Fintype.card A

def System.law [Fintype W] [Fintype Y] [Fintype B] (S : System X Y B W) (a : Bits B) (f : Bits B → Bits Y → Bits W → ℚ) : ℚ :=
  avg fun b : S.V => avg fun t : S.solutions (a+b.val) => f (a+b.val) t.val.1.val t.val.2

abbrev Words (I : Finset Y) (J : Finset W) (K : Finset B) := Bits K × Bits I × Bits J

def observe (I : Finset Y) (J : Finset W) (K : Finset B)
    (b : Bits B) (y : Bits Y) (z : Bits W) : Words I J K :=
  (fun i => b i,fun i => y i,fun i => z i)

namespace System

variable [Fintype W] (S : System X Y B W)

def slice (b : Bits B) : S.Z →ₗ[F] Module.Dual F (LinearMap.ker S.H) :=
  (LinearMap.ker S.H).subtype.dualMap.comp ((S.T b).comp S.Z.subtype)

def rank := Module.finrank F (LinearMap.range (S.slice S.star))


def first (b : Bits B) : S.solutions b →ₗ[F] S.Z :=
  (LinearMap.fst F _ _).comp (S.solutions b).subtype

def _root_.SoficEntropy.recordAt (I : Finset A) : Bits A →ₗ[F] Bits I :=
  LinearMap.pi (fun i : I => LinearMap.proj i.val)

def recording (I : Finset Y) (J : Finset W) (b : Bits B) :
    S.solutions b →ₗ[F] Bits I × Bits J :=
  ((recordAt I).comp (S.Z.subtype.comp (S.first b))).prod
    ((recordAt J).comp ((LinearMap.snd F _ _).comp (S.solutions b).subtype))

def completions (S : System X Y B W) (I : Finset Y) (J : Finset W) (b : Bits B)
    (a : Bits I × Bits J) := Nat.card {x : S.solutions b // S.recording I J b x = a}

abbrev Rows (X E : Type) (I : Finset Y) (J : Finset W) := E ⊕ X ⊕ ↥I ⊕ ↥J

/-- All checks, including the recorded bits, on unrestricted candidate
vectors. A row is indexed by a check, an x-coordinate, or a recorded bit. -/
def rows (H₂ : Bits Y →ₗ[F] Bits E) (I : Finset Y) (J : Finset W) (b : Bits B) : Bits Y × Bits W →ₗ[F] Bits (Rows X E I J) :=
  LinearMap.pi fun r =>
    match r with
    | .inl e => (LinearMap.proj e).comp (H₂.comp (LinearMap.fst F _ _))
    | .inr (.inl x) => (LinearMap.applyₗ (shape x)).comp
        ((S.T b).comp (LinearMap.fst F _ _) - (S.H.dualMap.comp pairing).comp (LinearMap.snd F _ _))
    | .inr (.inr (.inl i)) => (LinearMap.proj i.val).comp (LinearMap.fst F _ _)
    | .inr (.inr (.inr j)) => (LinearMap.proj j.val).comp (LinearMap.snd F _ _)

def rhs (X E : Type) {I : Finset Y} {J : Finset W} (a : Bits I × Bits J) :
    Bits (Rows X E I J) :=
  Sum.elim 0 (Sum.elim 0 (Sum.elim a.1 a.2))

def array (S : System X Y B W) (H₂ : Bits Y →ₗ[F] Bits E)
    (I : Finset Y) (J : Finset W) (T : Finset P) (b : P → S.V) :
    (P → Bits Y × Bits W) →ₗ[F] Bits (P × Rows X E I J) :=
  LinearMap.pi fun r =>
    let base := if r.1 ∈ T then (b r.1).val else S.star+(b r.1).val
    (LinearMap.proj r.2).comp ((S.rows H₂ I J base).comp (LinearMap.proj r.1))

def records (X E : Type) {I : Finset Y} {J : Finset W} (a : P → Bits I × Bits J) :
    Bits (P × Rows X E I J) := fun r => rhs X E (a r.1) r.2

def optimal (S : System X Y B W) (I : Finset Y) (J : Finset W) : Prop :=
  ∀ b : S.V, ∀ a : Bits I × Bits J,
    S.completions I J b.val a = 2 ^ S.rank ∧ S.completions I J (S.star+b.val) a = 1

end System

/-- At most Δ monomials through any x-coordinate. -/
def incidence [Fintype X] (S : System X Y B W) (Δ : ℕ) :=
  ∃ E : X → Finset (Y × B), (∀ i, (E i).card ≤ Δ) ∧
    ∀ b y x, S.T b y x = ∑ i, ∑ e ∈ E i, x i * y e.1 * b e.2

def distance {A : Type} [Fintype A] (U Z : Submodule F (Bits A)) (d : ℕ) :=
  ∀ v, (∀ a ∈ U, pairing v a = 0) → (∃ a ∈ Z, pairing v a ≠ 0) → d ≤ (nonzero v).card

def mismatch {V A : Type} [Fintype V] (x y : V → A) := (univ.filter fun i => x i ≠ y i).card

variable {V C : Type} [Fintype V]

def colour (x : V → C) (c : C) := univ.filter (fun v => x v = c)

def exits (a b : Equiv.Perm V) (E : Finset V) :=
  E.filter (fun v => a v ∉ E ∨ b v ∉ E)

/-- Uniform vertex expansion separately on each true colour class. -/
def expands (x : V → C) (a b : Equiv.Perm V) (k : ℕ) :=
  (∀ v, x (a v) = x v ∧ x (b v) = x v) ∧
  ∀ c, ∀ E ⊆ colour x c, 2 * E.card ≤ (colour x c).card → E.card ≤ k * (exits a b E).card

def disagreements {V A : Type} [Fintype V] (y : V → A) (a b : Equiv.Perm V) :=
  univ.filter fun v => y (a v) ≠ y v ∨ y (b v) ≠ y v

/-- The diagonal contribution records the proposed colours on marked
sites. The second term accounts for the uniform permutation of the rest. -/
def endpoints {C : Type} [MeasurableSpace C] (ν η : Measure C) (a : ℝ≥0∞) : Measure (C × C) :=
  η.map (fun x => (x,x)) + a • (ν-η).prod (ν-η)

def markedLaw {C Ω : Type} [MeasurableSpace C] [MeasurableSpace Ω] (μ : Measure Ω) (p : C → ℝ) (X Y : Ω → C) : Measure C :=
  (μ.withDensity (fun x => ENNReal.ofReal (p (X x)))).map Y

def rate (N n : ℕ) : EReal :=
  if n=0 then ⊥ else ↑(Real.log n / N)

/-- Window size is the first index. A fixed resolution is implicit. -/
def upper (N : ℕ → ℕ) (n : ℕ → ℕ → ℕ) :=
  ⨅ m, limsup (fun i => rate (N i) (n m i)) atTop

def lower (N : ℕ → ℕ) (n : ℕ → ℕ → ℕ) :=
  ⨅ m, liminf (fun i => rate (N i) (n m i)) atTop

open SoficEntropy.System

/-- All copy-layer pairs at one stage, one resolution. The first
component of a candidate name records accessible colours, not the type. -/
structure Stage where
  X : Type
  Y : Type
  B : Type
  W : Type
  E : Type
  P : Type
  V : Type
  A : Type
  [x : Fintype X]
  [y : Fintype Y]
  [w : Fintype W]
  [e : Fintype E]
  [p : Fintype P]
  [v : Fintype V]
  [a : Fintype A]
  S : System X Y B W
  H₂ : Bits Y →ₗ[F] Bits E
  I : Finset Y
  J : Finset W
  T : Finset P
  coef : P → S.V
  visible : V → A
  given : P → Bits I × Bits J
  kernel : LinearMap.ker H₂ = S.Z
  records_ok : S.optimal I J

attribute [instance] Stage.x Stage.y Stage.w Stage.e Stage.p Stage.v Stage.a

namespace Stage

variable (s : Stage)

abbrev Unknowns := s.P → Bits s.Y × Bits s.W
abbrev Name := (s.V → s.A) × s.Unknowns
abbrev Tests := s.P × Rows s.X s.E s.I s.J

def L := s.S.array s.H₂ s.I s.J s.T s.coef
def target := records s.X s.E s.given
def sites := Fintype.card s.V
def freeBits := s.S.rank * s.T.card

def allExact : Finset s.Unknowns := Finset.univ.filter fun u => s.L u = s.target

def enough (names : Finset s.Name) :=
  s.allExact.card ≤ 2 * (s.allExact.filter (fun u => (s.visible,u) ∈ names)).card

def checkCost (D : ℝ) :=
  (s.sites : ℝ) * Fintype.card s.A + (Fintype.card s.Tests : ℝ) * 2 ≤ D * s.sites

def recovers (names : Finset s.Name) (δ : ℝ) :=
  ∃ j k : ℕ, (j:ℝ) + k ≤ δ * s.sites ∧ ∀ z ∈ names,
    mismatch s.visible z.1 ≤ j ∧ mismatch s.target (s.L z.2) ≤ k

end Stage


end

section

variable {X Y B W : Type} [Fintype X] [Fintype Y] [Fintype B] [Fintype W]

theorem matching_marginals (S : System X Y B W) (C Δ d : ℕ)
    (hU : S.U ≤ S.Z) (hV : S.V ≤ S.L) (hs : S.star ∈ S.L)
    (fill : ∀ a ∈ LinearMap.range S.H, ∃ x, S.H x = a ∧
      (nonzero x).card ≤ C * (nonzero a).card)
    (d₂ : distance S.U S.Z d) (d₃ : distance S.V S.L d)
    (h₂ : ∀ b ∈ S.L, ∀ y ∈ S.U, ∀ x, S.H x = 0 → S.T b y x = 0)
    (h₃ : ∀ b ∈ S.V, ∀ y ∈ S.Z, ∀ x, S.H x = 0 → S.T b y x = 0)
    (ht : incidence S Δ) :
    (∀ (I : Finset Y) (J : Finset W) (K : Finset B),
      max I.card K.card + Δ * (C * J.card) < d → ∀ a : Words I J K,
      S.law 0 (fun b y z => if observe I J K b y z = a then 1 else 0) =
      S.law S.star (fun b y z => if observe I J K b y z = a then 1 else 0)) ∧
    ∃ (I : Finset Y) (J : Finset W), ∀ b : S.V, ∀ a : Bits I × Bits J,
      S.completions I J b.val a = 2 ^ S.rank ∧ S.completions I J (S.star+b.val) a = 1 := by
  sorry

end

section

variable {X Y B W E P : Type} [Fintype X] [Fintype W] [Fintype P]
variable {S : System X Y B W} {H₂ : Bits Y →ₗ[F] Bits E} {I : Finset Y} {J : Finset W}
open SoficEntropy.System

theorem completion_count (ho : S.optimal I J) (h : LinearMap.ker H₂ = S.Z)
    (T : Finset P) (b : P → S.V) (a : P → Bits I × Bits J) :
    Nat.card {v // S.array H₂ I J T b v = records X E a} = 2^(S.rank * T.card) := by
  sorry

end

section

variable {V A C : Type} [Fintype V] [Fintype A] [Fintype C] [Nonempty A]

theorem class_repair (x : V → C) (y : V → A) (a b : Equiv.Perm V) (k : ℕ)
    (hx : expands x a b k) :
    ∃ f : C → A, mismatch (f ∘ x) y ≤ k * (disagreements y a b).card := by
  sorry

end

section

variable {V C : Type} [Fintype V] [Fintype C]

theorem separated_colours [Nonempty C] (x y : V → C) (a b : Equiv.Perm V)
    (k e m : ℕ) (hx : expands x a b k)
    (hh : ∀ c, (colour y c).card ≤ (colour x c).card + e)
    (hsize : e + k * (disagreements y a b).card ≤ m)
    (hgap : ∀ c d, c ≠ d → m < (colour x c).card →
      (colour x d).card + m < (colour x c).card ∨ (colour x c).card < (colour x d).card) :
    mismatch x y ≤ k * (disagreements y a b).card +
      (univ.filter fun v => (colour x (x v)).card ≤ m).card := by
  sorry

end

section

variable {C Ω : Type} [MeasurableSpace C] [MeasurableSpace Ω]

theorem coupling_recovery (μ : Measure Ω) [IsFiniteMeasure μ] [MeasurableEq C]
    (p : C → ℝ) (hp : Measurable p) (hinj : Function.Injective p)
    (h0 : ∀ c, 0 ≤ p c) (h1 : ∀ c, p c ≤ 1) (X Y : Ω → C)
    (hx : Measurable X) (hy : Measurable Y) (hs : μ.map X = μ.map Y)
    [NullSingletonClass (μ.map X)] (a b : ℝ≥0∞)
    (he : endpoints (μ.map X) (markedLaw μ p X X) a =
      endpoints (μ.map X) (markedLaw μ p X Y) b) : X =ᵐ[μ] Y := by
  sorry

end

section

theorem prefix_entropy (s : ℕ → Stage) (names : (i : ℕ) → ℕ → Finset (s i).Name)
    (d D : ℝ) (hN : Tendsto (fun i => ((s i).sites : ℝ)) atTop atTop)
    (hr : Tendsto (fun i => ((s i).freeBits : ℝ) / (s i).sites) atTop (𝓝 d))
    (hD : ∀ᶠ i in atTop, (s i).checkCost D)
    (hl : ∀ m, ∀ᶠ i in atTop, (s i).enough (names i m))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ m, ∀ᶠ i in atTop, (s i).recovers (names i m) δ) :
    lower (fun i => (s i).sites) (fun m i => (names i m).card) = ↑(d * Real.log 2) ∧
    upper (fun i => (s i).sites) (fun m i => (names i m).card) = ↑(d * Real.log 2) := by
  sorry

end

end SoficEntropy

namespace SoficEntropy.Permutations
open Function Finset Filter Equiv Topology MeasureTheory
open scoped Classical

section

variable {V : Type} [Fintype V]

def failures (V : Type) [Fintype V] : Finset (Perm V × Perm V) :=
  univ.filter (fun p => ¬ expands (fun _ => ()) p.1 p.2 256)

theorem random_expansion {m : ℕ} (hm : m^4 ≤ Fintype.card V) :
    m * (failures V).card ≤ 9 * Fintype.card (Perm V)^2 := by
  sorry

variable {Ω : Type} [Fintype Ω]
variable {I : Type} [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]

theorem fix_permutations (f : ∀ i, Ω → Perm (U i) × Perm (U i))
    (hu : ∀ i p, (univ.filter fun x => f i x = p).card * Fintype.card (Perm (U i))^2 =
      Fintype.card Ω)
    (hm : ∀ i, (18 * Fintype.card I + 1)^4 ≤ Fintype.card (U i))
    (loss : Ω → ℝ) (hl : ∀ x, 0 ≤ loss x) (δ : ℝ) (hδ : 0 < δ)
    (he : 2 * ∑ x, loss x < δ * Fintype.card Ω) :
    ∃ x, loss x < δ ∧ ∀ i, expands (fun _ => ()) (f i x).1 (f i x).2 256 ∧
      ∀ v w, Relation.ReflTransGen (fun r s => s = (f i x).1 r ∨ s = (f i x).2 r) v w := by
  sorry

end

section

variable {V : Type} [Fintype V]
def av (f : V → ℝ) : ℝ := (∑ v, f v) / Fintype.card V

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T U : X → X}

def shift (hT : MeasurePreserving T μ μ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ T hT

def embed (μ : Measure X) [IsProbabilityMeasure μ] : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ

end

section

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [NormalSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.WeaklyRegular] {T U : X → X}

theorem limit_gap {V : ℕ → Type} [∀ i, Fintype (V i)]
    (a b : ∀ i, Equiv.Perm (V i)) (x : ∀ i, V i → X)
    (hT : MeasurePreserving T μ μ) (hU : MeasurePreserving U μ μ)
    (ct : Continuous T) (cu : Continuous U)
    (ht : ∀ i v, x i (a i v) = T (x i v)) (hu : ∀ i v, x i (b i v) = U (x i v))
    (he : ∀ᶠ i in atTop, expands (fun _ => ()) (a i) (b i) 256)
    (hw : ∀ f : C(X,ℝ), Tendsto (fun i => av (fun v => f (x i v))) atTop
      (𝓝 (∫ y, f y ∂μ)))
    (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 - (inner ℝ f (embed μ 1)) ^ 2 ≤ 1048576 *
      (‖f - shift hT f‖ ^ 2 + ‖f - shift hU f‖ ^ 2) := by
  sorry

end

namespace Names

variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

structure Test (G : Type) where
  win : Finset G
  depth : ℕ
  tol : ℝ
  pos : 0 < tol

def agrees (π : ∀ p, A → B p) (F : Finset G) (p : ℕ) (x y : G → A) : Prop :=
  ∀ g ∈ F, π p (x g) = π p (y g)

def freq (φ : V → G → A) (C : Set (G → A)) : ℝ :=
  ((univ.filter fun v => φ v ∈ C).card : ℝ) / Fintype.card V

def Good (π : ∀ p, A → B p) (μ : Set (G → A) → ℝ) (t : Test G) (φ : V → G → A) : Prop :=
  ∀ C : Set (G → A), (∀ x y, agrees π t.win t.depth x y → (x ∈ C ↔ y ∈ C)) →
    |freq φ C - μ C| ≤ t.tol

def name (σ : G →* Perm V) (f : V → A) (v : V) (g : G) := f (σ g v)

def words (π : ∀ p, A → B p) (μ : Set (G → A) → ℝ) (p : ℕ)
    (t : Test G) (σ : G →* Perm V) : Finset (V → B p) :=
  univ.filter fun w => ∃ f : V → A, Good π μ t (name σ f) ∧ π p ∘ f = w

def models (π : ∀ p, A → B p) (d : (G → A) → (G → A) → ℝ) (μ : Set (G → A) → ℝ)
    (t : Test G) (σ : G →* Perm V) (ε : ℝ) (S : Finset (V → G → A)) : Prop :=
  (∀ φ ∈ S, Good π μ t φ ∧ ∀ g ∈ t.win,
    ∑ v, d (φ (σ g v)) (fun h => φ v (h*g)) ^ 2 ≤ t.tol^2 * Fintype.card V) ∧
  ∀ φ ∈ S, ∀ ψ ∈ S, φ ≠ ψ → ∃ v, ε ≤ d (φ v) (ψ v)

def exactRate (π : ∀ p, A → B p) (μ : Set (G → A) → ℝ)
    {W : ℕ → Type} [∀ i, Fintype (W i)] (σ : ∀ i, G →* Perm (W i)) : EReal :=
  ⨆ p, ⨅ t, limsup (fun i => rate (Fintype.card (W i)) (words π μ p t (σ i)).card) atTop

def pack (π : ∀ p, A → B p) (d : (G → A) → (G → A) → ℝ) (μ : Set (G → A) → ℝ)
    (ε : ℝ) (t : Test G) (σ : G →* Perm V) : EReal :=
  ⨆ S, ⨆ (_ : models π d μ t σ ε S), rate (Fintype.card V) S.card

def entropy (π : ∀ p, A → B p) (d : (G → A) → (G → A) → ℝ) (μ : Set (G → A) → ℝ)
    {W : ℕ → Type} [∀ i, Fintype (W i)] (σ : ∀ i, G →* Perm (W i)) : EReal :=
  ⨆ ε : Set.Ioi (0 : ℝ), ⨅ t, limsup (fun i => pack π d μ ε.val t (σ i)) atTop

variable {W : ℕ → Type} [∀ i, Fintype (W i)] (σ : ∀ i, G →* Perm (W i))

/-- The actual projected names admit a lossless finite encoding by
the stage variables. One can choose the encoding for each test. -/
def Counts (π : ∀ p, A → B p) (μ : Set (G → A) → ℝ)
    (σ : ∀ i, G →* Perm (W i)) (p : ℕ) (r : ℝ) : Prop :=
  ∃ (s : ℕ → Stage) (names : (i : ℕ) → Test G → Finset (s i).Name) (D : ℝ),
    (∀ i, Fintype.card (W i) = (s i).sites) ∧
    (∀ i t, (words π μ p t (σ i)).card = (names i t).card) ∧
    Tendsto (fun i => ((s i).sites : ℝ)) atTop atTop ∧
    Tendsto (fun i => ((s i).freeBits : ℝ) / (s i).sites) atTop (𝓝 r) ∧
    (∀ᶠ i in atTop, (s i).checkCost D) ∧
    (∀ t, ∀ᶠ i in atTop, (s i).enough (names i t)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ t, ∀ᶠ i in atTop, (s i).recovers (names i t) δ

variable [∀ i, Nonempty (W i)] [TopologicalSpace A] [CompactSpace A]

theorem counting_names
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    (hd : Continuous (fun z : (G → A) × (G → A) => d z.1 z.2))
    (h0 : ∀ x, d x x = 0) (hp : ∀ x y, x ≠ y → 0 < d x y) :
    entropy π d μ σ = exactRate π μ σ := by
  sorry

theorem full_rate
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    (hd : Continuous (fun z : (G → A) × (G → A) => d z.1 z.2))
    (h0 : ∀ x, d x x = 0) (hp : ∀ x y, x ≠ y → 0 < d x y)
    (r : ℕ → ℝ) (hh : ∀ p, Counts π μ σ p (r p)) :
    entropy π d μ σ = ⨆ p, ((r p * Real.log 2 : ℝ) : EReal) := by
  sorry

end Names
end SoficEntropy.Permutations

namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical
namespace Names
open MeasureTheory Topology
variable {G A : Type} {B : ℕ → Type} {π : ∀ p : ℕ, A → B p}
  [TopologicalSpace A]

variable [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace (G → A)]
section
variable {V : Type} [Fintype V] [Nonempty V]

def empirical (φ : V → G → A) : Measure (G → A) :=
  (Fintype.card V : ENNReal)⁻¹ • Measure.sum (fun v => Measure.dirac (φ v))

end

variable [∀ p, Fintype (B p)]
theorem weak_tests {I : Type*} (l : Filter I)
    (μ : Measure (G → A)) [IsProbabilityMeasure μ]
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (φ : ∀ i, W i → G → A)
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2}) :
    (∀ f : C(G → A,ℝ), Tendsto (fun i => ∫ x, f x ∂empirical (φ i)) l (𝓝 (∫ x, f x ∂μ))) ↔
      ∀ t : Test G, ∀ᶠ i in l, Good π μ.real t (φ i) := by
  sorry

end Names
end SoficEntropy.Permutations
