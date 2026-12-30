module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Equiv Finset
namespace ProductVolume
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An alternating real cocycle of sup norm at most one on a simplex.
The entries are indexed by permutations; only the images of the slots in
`S` are read. Inserting a new vertex and moving it in turn to every slot
of the face gives the unsigned replacement form of the cocycle identity. -/
structure Face (S : Finset V) (f : Perm V → ℝ) : Prop where
  localize : ∀ σ τ : Perm V, (∀ i ∈ S, σ i = τ i) → f σ = f τ
  alt : ∀ (σ : Perm V) (i j : V), i ∈ S → j ∈ S → i ≠ j →
    f (σ * swap i j) = -f σ
  closed : ∀ (σ : Perm V) (j : V), j ∉ S → (∑ i ∈ S, f (σ * swap i j)) = f σ
  bound : ∀ σ : Perm V, |f σ| ≤ 1

/-- An oriented simplex, evaluated by the alternating Alexander–Whitney
product. Use face slot sets `S` and `insert r Sᶜ` for a pivot `r ∈ S`.
Ordering slots differently changes at most the sign. -/
def cup (f g : Perm V → ℝ) : ℝ :=
  (∑ σ : Perm V, f σ * ((Perm.sign σ : ℤ) * g σ)) / Fintype.card (Perm V)

/-- The parity-corrected denominator in the Euclidean estimate. -/
def weight (d : ℕ) := if d % 2 = 0 then d + 1 else d + 2

end
end ProductVolume

namespace ProductVolume

noncomputable section

/-- Finite real chains, with the ℓ¹ norm. The algebraic dual consists of all
cochains. Completion would lose potentially unbounded primitives. -/
@[implicit_reducible] def Chain (α : Type*) := α →₀ ℝ

namespace Chain

variable {α β : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : AddCommGroup (Chain α) := inferInstanceAs (AddCommGroup (α →₀ ℝ))
instance : Module ℝ (Chain α) := inferInstanceAs (Module ℝ (α →₀ ℝ))
instance : Norm (Chain α) := ⟨fun x => Finsupp.sum x (fun _ a => ‖a‖)⟩

theorem norm_sum (x : Chain α) :
    ‖x‖ = ∑ a ∈ Finsupp.support x, ‖Finsupp.toFun x a‖ := rfl

theorem norm_core (α : Type*) : NormedSpace.Core ℝ (Chain α) where
  norm_nonneg := by intro x; rw [norm_sum]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  norm_triangle := by
    classical
    intro x y
    let s := Finsupp.support x ∪ Finsupp.support y
    have hu (z : Chain α) (hz : Finsupp.support z ⊆ s) :
        ‖z‖ = ∑ a ∈ s, ‖Finsupp.toFun z a‖ :=
      Finsupp.sum_of_support_subset z hz (fun _ a => ‖a‖) (by simp)
    rw [hu (x+y) (Finsupp.support_add (g₁ := (x : α →₀ ℝ)) (g₂ := (y : α →₀ ℝ))),
      hu x Finset.subset_union_left,hu y Finset.subset_union_right,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact norm_add_le (Finsupp.toFun x a) (Finsupp.toFun y a)
  norm_smul := by
    intro c x
    change Finsupp.sum (c • (x : α →₀ ℝ)) (fun _ a => ‖a‖) = _
    rw [Finsupp.sum_smul_index (by simp),norm_sum,Finset.mul_sum]
    simp [Finsupp.sum,norm_mul]
    rfl
  norm_eq_zero_iff := by
    intro x
    rw [norm_sum]
    constructor
    · intro h
      apply Finsupp.ext; intro a
      by_contra hn
      have hh := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => norm_nonneg (Finsupp.toFun x i))).mp h a (Finsupp.mem_support_iff.mpr hn)
      exact hn (norm_eq_zero.mp hh)
    · intro h
      simp [h]

instance : NormedAddCommGroup (Chain α) := NormedAddCommGroup.ofCore (norm_core α)
instance : NormedSpace ℝ (Chain α) := ⟨fun c x => ((norm_core α).norm_smul c x).le⟩

def basis (a : α) : Chain α := Finsupp.single a 1

@[simp] theorem norm_basis (a : α) : ‖basis a‖ = 1 := by
  change Finsupp.sum (Finsupp.single a (1:ℝ)) (fun _ x => ‖x‖) = 1
  rw [Finsupp.sum_single_index (by simp),norm_one]

end Chain
namespace Chain
def bind.{u_1,u_2} {A : Type u_1} {B : Type u_2} (f : A → Chain B) : Chain A →ₗ[ℝ] Chain B :=
  Finsupp.linearCombination ℝ f

end Chain
end
end ProductVolume

open Convexity
namespace ProductVolume.Singular
noncomputable section
universe u v
/-- Simplices with pullback by all maps of vertices. The index counts vertices,
so a simplex in degree d has d+1 vertices. -/
structure Family where
  obj : ℕ → Type u
  res : ∀ {m n}, obj n → (Fin m → Fin n) → obj m
  identity : ∀ {n} (x : obj n), res x id = x
  compose : ∀ {k m n} (x : obj n) (f : Fin m → Fin n) (g : Fin k → Fin m),
    res (res x f) g = res x (f ∘ g)

abbrev standard (V : Type u) : Family where
  obj n := Fin n → V
  res x f := x ∘ f
  identity _ := rfl
  compose _ _ _ := rfl

/-- All continuous singular simplices of a topological space. -/
abbrev singular (X : Type u) [TopologicalSpace X] : Family where
  obj n := C(StdSimplex ℝ (Fin n), X)
  res x f := ⟨fun y => x (y.map f), x.continuous.comp (StdSimplex.continuous_map ℝ f)⟩
  identity x := by ext y; simp
  compose x f g := by ext y; simp [StdSimplex.map_comp]

abbrev C (K : Family) (n : ℕ) := Chain (K.obj n)
abbrev Co (K : Family) (n : ℕ) := C K n →ₗ[ℝ] ℝ

open Chain
variable {K : Family.{u}} {m n : ℕ}

/-- Signed deletion boundary, including the augmentation in arity one. -/
def bd (K : Family) (n : ℕ) : C K (n+1) →ₗ[ℝ] C K n :=
  bind (fun x => ∑ i : Fin (n+1), (-1:ℝ)^i.val • basis (K.res x i.succAbove))

/-- The quotient seminorm on cycles, written on representatives. -/
def volume (K : Family) (n : ℕ) (x : C K n) : ℝ :=
  ‖(LinearMap.range (bd K n)).mkQ x‖

def Closed (h : Co K n) : Prop := ∀ x, h (bd K n x) = 0

def BoundedBy (h : Co K n) (c : ℝ) : Prop := ∀ x, |h (basis x)| ≤ c

def sgn (σ : Perm (Fin n)) : ℝ := ((Perm.sign σ : ℤ) : ℝ)

def mass (n : ℕ) : ℝ := Fintype.card (Perm (Fin n))

def alt (K : Family) (n : ℕ) : C K n →ₗ[ℝ] C K n :=
  Chain.bind (fun x => (mass n)⁻¹ • ∑ σ : Perm (Fin n), sgn σ • basis (K.res x σ))

def alternating.{u_1} {K : Family.{u_1}} {n : ℕ} (h : Co K n) : Co K n := h.comp (alt K n)

def front (p q : ℕ) : Fin (p+1) ↪ Fin (p+q+1) :=
  ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (@Fin.val (p+q+1)) h)⟩

def back (p q : ℕ) : Fin (q+1) ↪ Fin (p+q+1) :=
  ⟨fun i => ⟨p+i.val,by omega⟩,fun i j h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (p+q+1)) h))⟩

abbrev product (K L : Family) : Family where
  obj n := K.obj n × L.obj n
  res x f := (K.res x.1 f,L.res x.2 f)
  identity _ := by simp [K.identity,L.identity]
  compose _ _ _ := by simp [K.compose,L.compose]

variable {K L : Family} {p q : ℕ}

def AW (f : Co K (p+1)) (g : Co L (q+1)) : Co (product K L) (p+q+1) :=
  Finsupp.linearCombination ℝ (fun z : K.obj (p+q+1) × L.obj (p+q+1) =>
    f (basis (K.res z.1 (front p q))) * g (basis (L.res z.2 (back p q))))

/-- Arity p and q. A generator is a list of visited grid points. -/
abbrev Grid (p q : ℕ) := standard (Fin p × Fin q)
abbrev Path (p q n : ℕ) := Fin n → Fin p × Fin q
abbrev Box (p q n : ℕ) := C (Grid p q) n

variable {p q n : ℕ}

def pathX (f : Path p (q+1) n) : Path (p+1) (q+1) (n+1) :=
  Fin.cons (0,0) (fun j => ((f j).1.succ,(f j).2))

def pathY (f : Path (p+1) q n) : Path (p+1) (q+1) (n+1) :=
  Fin.cons (0,0) (fun j => ((f j).1,(f j).2.succ))

def X (p q n : ℕ) : Box p (q+1) n →ₗ[ℝ] Box (p+1) (q+1) (n+1) :=
  Chain.bind (fun f => basis (pathX f))

def Y (p q n : ℕ) : Box (p+1) q n →ₗ[ℝ] Box (p+1) (q+1) (n+1) :=
  Chain.bind (fun f => basis (pathY f))

/-- The signed shuffle chain. Each path begins at the origin. A vertical
first step crosses p future horizontal steps, giving the factor (-1)^p.
When a grid has an empty axis its chain is zero. -/
def stair : (p q n : ℕ) → Box p q n
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | _+1, _+1, 0 => 0
  | p+1, q+1, 1 => basis (fun _ => (0,0) : Path (p+1) (q+1) 1)
  | p+1, q+1, n+2 =>
    X p q (n+1) (stair p (q+1) (n+1)) +
      (-1:ℝ)^p • Y p q (n+1) (stair (p+1) q (n+1))

def gridMap (K L : Family) (x : K.obj p) (y : L.obj q) (n : ℕ) :
    Box p q n →ₗ[ℝ] C (product K L) n :=
  Chain.bind (fun f =>
    basis (K.res x (Prod.fst ∘ (f : Path p q n)), L.res y (Prod.snd ∘ f)))

/-- Bilinear extension of an arbitrary staircase chain on the grid. -/
def fromGrid (K L : Family) (z : Box p q n) :
    C K p →ₗ[ℝ] C L q →ₗ[ℝ] C (product K L) n :=
  Finsupp.linearCombination ℝ (fun x : K.obj p =>
    Chain.bind (fun y : L.obj q => gridMap K L x y n z))

/-- The real signed shuffle product on chains. -/
def cross (K L : Family) (p q : ℕ) :=
  fromGrid K L (stair (p+1) (q+1) (p+q+1))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}

abbrev paired (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  product (singular X) (singular Y)

def together (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    C (paired X Y) n →ₗ[ℝ] C (singular (X × Y)) n :=
  Chain.bind (fun z => basis (z.1.prodMk z.2))

def shuffle (x : C (singular X) (p+1)) (y : C (singular Y) (q+1)) :=
  together X Y (p+q+1) (cross (singular X) (singular Y) p q x y)

/-- Positive-degree real singular homology. We take the image of cycles in
the seminormed quotient by all boundaries, retaining the non-Hausdorff part. -/
def homology (X : Type*) [TopologicalSpace X] (p : ℕ) :=
  (LinearMap.ker (bd (singular X) p)).map
    (LinearMap.range (bd (singular X) (p+1))).mkQ

abbrev Hom (X : Type*) [TopologicalSpace X] (p : ℕ) := ↥(homology X p)

def cl (x : C (singular X) (p+1)) (hx : bd (singular X) p x = 0) : Hom X p :=
  ⟨(LinearMap.range (bd (singular X) (p+1))).mkQ x,x,hx,rfl⟩

end
end ProductVolume.Singular

namespace ProductVolume.Singular
open Chain
noncomputable section
variable {K : Family} {p q n : ℕ}
def internal (f : Co K (p+1)) (g : Co K (q+1)) : Co K (p+q+1) :=
  Finsupp.linearCombination ℝ (fun z : K.obj (p+q+1) =>
    f (basis (K.res z (front p q))) * g (basis (K.res z (back p q))))

def bounded (f : Co K n) : Prop := ∃ c : ℝ, 0 ≤ c ∧ BoundedBy f c
def sameClass (f g : Co K (n+1)) : Prop :=
  ∃ h : Co K n, bounded h ∧ ∀ x, f x - g x = h (bd K n x)
def bounds (f : Co K (n+1)) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ g, sameClass g f ∧ BoundedBy g c}
def classNorm (f : Co K (n+1)) := sInf (bounds f)
end
end ProductVolume.Singular

namespace ProductVolume.Singular
open Chain
noncomputable section
variable {K : Family} {p q n : ℕ}
def fstSlots (e : n = p+q) (i : Fin (p+1)) : Fin (n+1) := ⟨i.val,by omega⟩
def sndSlots (e : n = p+q) (i : Fin (q+1)) : Fin (n+1) := ⟨p+i.val,by omega⟩

def sameProduct (e : n = p+q) (f : Co K (p+1)) (g : Co K (q+1)) : Co K (n+1) :=
  Finsupp.linearCombination ℝ (fun z : K.obj (n+1) =>
    f (basis (K.res z (fstSlots e))) * g (basis (K.res z (sndSlots e))))

def prepend (f : Co K 3) (g : Co K (n+1)) := sameProduct (n:=n+2) (by omega) f g

def aug (K : Family) : Co K 1 := Finsupp.linearCombination ℝ (fun _ => 1)

def cups (f : ℕ → Co K 3) : (r : ℕ) → Co K (2*r+1)
  | 0 => aug K
  | r+1 => prepend (f r) (cups f r)

def oddProd (r : ℕ) := ∏ i ∈ range r, (2*i+1:ℝ)
def squareConstant (k : ℕ) := (2*k+1:ℝ)*((2*k-1:ℝ)/3)^k / (oddProd k)^2

universe u

def compShuffle {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}
    (e : n = p+q) (a : C (singular X) (p+1)) (b : C (singular Y) (q+1)) :
    C (singular (X × Y)) (n+1) :=
  e.symm ▸ shuffle a b

/-- Iteration of the signed shuffle. The last argument is the product of the
seminorms of the initial degree-two cycles. -/
inductive ChainSeries :
    (k : ℕ) → (X : Type u) → [TopologicalSpace X] → C (singular X) (2*k+1) → ℝ → Prop
  | start {X : Type u} [TopologicalSpace X] (a : C (singular X) 3)
      (ha : bd (singular X) 2 a = 0) : ChainSeries 1 X a (volume (singular X) 3 a)
  | step {k : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (a : C (singular X) 3) (ha : bd (singular X) 2 a = 0)
      (b : C (singular Y) (2*k+1)) {v : ℝ} (h : ChainSeries k Y b v) :
      ChainSeries (k+1) (X × Y) (compShuffle (by omega) a b) (volume (singular X) 3 a * v)
end
end ProductVolume.Singular

namespace ProductVolume.Singular
open Chain
noncomputable section
variable {K : Family} {m n : ℕ}
def rest (K : Family) (f : Fin m → Fin n) : C K n →ₗ[ℝ] C K m :=
  Chain.bind (fun x => basis (K.res x f))
end
end ProductVolume.Singular

namespace ProductVolume
noncomputable section
open Equiv Finset Singular
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
  {r : V} {f g : Perm V → ℝ}

/-- The parity-sensitive squared bound for one alternating cup product. -/
theorem euclidean_bound (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hs : S.card = p + 1) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    (weight p : ℝ) * weight q * cup f g ^ 2 ≤ Fintype.card V := by
  sorry

/-- The two uniform local constants. -/
theorem simplex_bound (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : S.card = p + 1) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    |cup f g| ≤ if p = 2 ∧ q = 2 then 2 / 3 else 3 / 5 := by
  sorry

/-- The sharp estimate with a factor of degree two. -/
theorem tournament_bound (q : ℕ) (hS : S.card = 3) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    2 * (q + ↑(q % 2) + 1 : ℝ) * |cup f g| ≤ (q + ↑(q % 2) + 2 : ℝ) := by
  sorry

/-- An extremal pair of cocycles exists for every grid of slots. -/
theorem tournament_attainment {N : ℕ} {r : Fin N} (q : ℕ) {S : Finset (Fin N)} (hS : S.card = 3) (ht : Sᶜ.card = q) (hr : r ∈ S) :
    ∃ f g : Perm (Fin N) → ℝ, Face S f ∧ Face (insert r Sᶜ) g ∧
      2 * (q + ↑(q % 2) + 1 : ℝ) * cup f g = (q + ↑(q % 2) + 2 : ℝ) := by
  sorry

variable {K L : Family} {p q : ℕ}

/-- Proposition 4.1 on bounded cohomology, with the quotient seminorm expressed on representatives. -/
theorem square_bound (f : Co K 3) (hf : Closed f) (b : bounded f) :
    Closed (internal f f) ∧ bounded (internal f f) ∧
    (∀ g : Co K 3, bounded g → sameClass g f → sameClass (internal g g) (internal f f)) ∧
    classNorm (internal f f) ≤ 5/12*(classNorm f)^2 := by
  sorry

/-- The 5/12 bound for the alternating square of each bounded cocycle on every simplex. -/
theorem square_local (f : Co K 3) (hf : Closed f) (b : BoundedBy f 1) :
    BoundedBy (alternating (internal (alternating f) (alternating f))) (5/12) := by
  sorry

/-- Sharpness for a four-simplex, without any assertion of global sharpness. -/
theorem square_example : ∃ f : Co (standard (Fin 5)) 3, Closed f ∧ BoundedBy f 1 ∧
      alternating (internal (alternating f) (alternating f)) (Chain.basis (id : Fin 5 → Fin 5)) = 5/12 := by
  sorry

/-- Proposition 4.2 on the unreduced bounded cohomology of arbitrary simplex families. -/
theorem many_cups (k : ℕ) (f : ℕ → Co K 3) (h : ∀ i < k, Closed (f i)) (b : ∀ i < k, bounded (f i)) :
    Closed (cups f k) ∧ bounded (cups f k) ∧
    (∀ g : ℕ → Co K 3, (∀ i < k, bounded (g i)) → (∀ i < k, sameClass (g i) (f i)) →
      sameClass (cups g k) (cups f k)) ∧
    classNorm (cups f k) ≤ √(squareConstant k) * ∏ i ∈ range k, classNorm (f i) := by
  sorry

/-- Corollary of Proposition 4.2 for iterated products of two-cycles in arbitrary spaces. -/
theorem many_products (k : ℕ) (X : Type*) [TopologicalSpace X]
    (a : C (singular X) (2*k+1)) (v : ℝ) (h : ChainSeries k X a v) :
    bd (singular X) (2*k) a = 0 ∧ v ≤ √(squareConstant k) * volume (singular X) (2*k+1) a := by
  sorry

/-- Bound on the averaged cup on arbitrary simplex families. -/
theorem cup_bound (hp : 2 ≤ p) (hq : 2 ≤ q)
    (f : Co K (p+1)) (g : Co L (q+1)) (hf : Closed f) (hg : Closed g)
    (bf : BoundedBy f 1) (bg : BoundedBy g 1) :
    BoundedBy (alternating (AW (alternating f) (alternating g)))
      (if p = 2 ∧ q = 2 then 2 / 3 else 3 / 5) := by
  sorry

/-- Alexander–Whitney against the signed shuffle with alternating first input. -/
theorem cross_pairing (f : Co K (p+1)) (g : Co L (q+1)) (x : C K (p+1)) (y : C L (q+1)) :
    AW (alternating f) g (cross K L p q x y) = alternating f x * g y := by
  sorry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A positive-degree-one class has zero seminorm. -/
theorem one_vanishes (x : C (singular X) 2) (hx : bd (singular X) 1 x = 0) :
    volume (singular X) 2 x = 0 := by
  sorry

/-- The shuffle of two cycles is a cycle in positive total degree. -/
theorem shuffle_closed (h : 0 < p+q) (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
    (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0) :
    bd (singular (X × Y)) (p+q) (shuffle x y) = 0 := by
  sorry

/-- The lower bounds for real singular cycles in every positive bidegree. -/
theorem lower_cycles (hp : 0 < p) (hq : 0 < q)
    (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
    (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0) :
    (if p = 2 ∧ q = 2 then 3 / 2 else 5 / 3) * volume (singular X) (p+1) x *
      volume (singular Y) (q+1) y ≤ volume (singular (X × Y)) (p+q+1) (shuffle x y) := by
  sorry

/-- The homological product is well-defined and has the asserted seminorm bounds. -/
theorem lower_homology (hp : 0 < p) (hq : 0 < q) (a : Hom X p) (b : Hom Y q) :
    ∃ c : Hom (X × Y) (p+q),
      (∀ (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
        (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0),
        cl x hx = a → cl y hy = b →
          (LinearMap.range (bd (singular (X × Y)) (p+q+1))).mkQ (shuffle x y) = c.val) ∧
      (if p = 2 ∧ q = 2 then 3 / 2 else 5 / 3) * ‖a‖ * ‖b‖ ≤ ‖c‖ := by
  sorry

/-- An isometric skew lift of any real singular chain with vanishing zeroth face. -/
theorem gluing {n : ℕ} (x : C (singular X) (n+2))
    (hx : rest (singular X) (0 : Fin (n+2)).succAbove x = 0) :
    ∃ z : C (singular X) (n+3),
      rest (singular X) (0 : Fin (n+3)).succAbove z = x ∧
      rest (singular X) (Equiv.swap 0 1) z = -z ∧ ‖z‖ = ‖x‖ := by
  sorry

/-- Theorem 1.2 with stronger savings for first degree two and three. -/
theorem upper_homology (hp : 2 ≤ p) (h4 : p ≤ 4) (hq : p ≤ q) (ne : p ≠ 4 ∨ q ≠ 4)
    (a : Hom X p) (b : Hom Y q) :
    ∃ c : Hom (X × Y) (p+q),
      (∀ (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
        (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0),
        cl x hx = a → cl y hy = b →
          (LinearMap.range (bd (singular (X × Y)) (p+q+1))).mkQ (shuffle x y) = c.val) ∧
      ‖c‖ ≤ (((p+q).choose p : ℝ) - (if p = 2 then 3/2 else if p = 3 then 1 else 1/48))
        * ‖a‖ * ‖b‖ := by
  sorry

end
end ProductVolume

namespace ProductVolume.Singular.Paired
open Chain
open scoped Classical
noncomputable section

section
variable {K : Family} {n : ℕ} {I : Type*} [Fintype I]

def listChain (a : I → K.obj (n+1)) (e w : I → ℝ) : C K (n+1) :=
  ∑ i, (w i * e i) • basis (a i)

def face (a : I → K.obj (n+1)) (t : I × Fin (n+1)) : K.obj n :=
  K.res (a t.1) t.2.succAbove

def orientation (e : I → ℝ) (t : I × Fin (n+1)) : ℝ :=
  e t.1 * (-1:ℝ)^t.2.val

end

section
variable {K : Family} {n m : ℕ}

def glued (K : Family) (n m : ℕ) (x : C K (n+1)) : Prop :=
  ∃ (a : Fin m → K.obj (n+1)) (e : Fin m → ℝ),
    (∀ i, e i = 1 ∨ e i = -1) ∧ x = listChain (K := K) a e (fun _ => 1) ∧
    ∀ b : K.obj n, Nonempty
      ({t : Fin m × Fin (n+1) // face (K := K) a t = b ∧ orientation e t = 1} ≃
       {t : Fin m × Fin (n+1) // face (K := K) a t = b ∧ orientation e t = -1})

end

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

def tests (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ) (D : ℝ) : Prop :=
  ∀ (m l : ℕ) (x : C (singular X) (p+1)) (y : C (singular Y) (q+1)),
    glued (singular X) p m x → glued (singular Y) q l y →
    volume (singular (X × Y)) (p+q+1) (shuffle x y) ≤ D * m * l

end

variable {K : Family} {n m : ℕ}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

theorem cycle_of_pairing {x : C K (n+1)} (hg : glued K n m x) : bd K n x = 0 := by
  sorry

theorem exact_decomposition (x : C K (n+1)) (h : bd K n x = 0) :
    ∃ l : List (ℝ × ℕ × C K (n+1)),
      (∀ t ∈ l, 0 < t.1 ∧ glued K n t.2.1 t.2.2) ∧
      (l.map (fun t => t.1 • t.2.2)).sum = x ∧
      (l.map (fun t => t.1 * (t.2.1:ℝ))).sum = ‖x‖ := by
  sorry

theorem test_criterion {D : ℝ} (hd : 0 ≤ D) (h : 0 < p+q) :
    tests X Y p q D ↔
    ∀ (x : C (singular X) (p+1)) (y : C (singular Y) (q+1)),
      bd (singular X) p x = 0 → bd (singular Y) q y = 0 →
      volume (singular (X × Y)) (p+q+1) (shuffle x y) ≤
        D * volume (singular X) (p+1) x * volume (singular Y) (q+1) y := by
  sorry

theorem surface_reduction :
    tests X Y 2 2 (3/2) ↔
    ∀ (x : C (singular X) 3) (y : C (singular Y) 3),
      bd (singular X) 2 x = 0 → bd (singular Y) 2 y = 0 →
      volume (singular (X × Y)) 5 (shuffle x y) =
        3/2 * volume (singular X) 3 x * volume (singular Y) 3 y := by
  sorry

end
end ProductVolume.Singular.Paired
