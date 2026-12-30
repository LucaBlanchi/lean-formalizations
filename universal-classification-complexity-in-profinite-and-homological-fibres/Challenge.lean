module
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Computability.RE

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Floor
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FiniteIndexNormalSubgroup
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid CategoryTheory ProfiniteGrp ProfiniteCompletion
abbrev Double (R : Type) [Group R] := Coprod R R

def Invisible (Q : Type) [Group Q] :=
  ∀ (D : Type) [Group D] [Finite D] (φ : Q →* D) (q : Q), φ q = 1
abbrev Lattice (ι : Type) := Multiplicative (ι → ℤ)
abbrev Plane := Lattice (Fin 2)
abbrev RankFour := Plane × Plane

def NoTorsion (G : Type) [Group G] := ∀ (x : G) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1

def AbstractComm (G H : Type) [Group G] [Group H] :=
  ∃ (K : Subgroup G) (L : Subgroup H), K.FiniteIndex ∧ L.FiniteIndex ∧ Nonempty (K ≃* L)
abbrev Hat (G : Type) [Group G] := completion (GrpCat.of G)

def area (x y : Plane) := x.toAdd 0 * y.toAdd 1 - x.toAdd 1 * y.toAdd 0

def Special {G : Type} [Group G] (σ : G →* MulAut Plane) :=
  ∀ w x y, area (σ w x) (σ w y) = area x y

variable {V R : Type} [CommGroup V] [Group R]

def Rigid (σ : R →* MulAut V) :=
  ∀ (W : Type) [Group W] (p q : W →* R), p.range.FiniteIndex → q.range.FiniteIndex →
    ∀ T : V →* V, T ≠ 1 → (∀ w a, T (σ (p w) a) = σ (q w) (T a)) →
      ∃ c : R, ∀ w, q w = MulAut.conj c (p w)
abbrev Base (Y : Type) := Double (FreeGroup Y)

def FiniteRecipe {X Y : Type} (ρ : FreeGroup X → Base Y →* MulAut RankFour) :=
  ∃ (A B : Base Y →* MulAut Plane) (E : FreeGroup X →* MulAut Plane)
    (t : MulAut Plane), Special A ∧ Special B ∧ Special E ∧
    (∀ a b, area (t a) (t b) = area a b) ∧
    ∀ w b, ρ w (Coprod.inl b) = MulEquiv.prodCongr (A (Coprod.inl b)) (B (Coprod.inl b)) ∧
      ρ w (Coprod.inr b) = MulEquiv.prodCongr (A (Coprod.inr b))
        (MulAut.conj (E w * t) (B (Coprod.inr b)))
abbrev GroupOf {Y : Type} (φ : Base Y →* MulAut RankFour) :=
  SemidirectProduct RankFour (Base Y) φ

def Classifies {K X Y : Type} [Group K] (π : FreeGroup X →* K)
    (ρ : FreeGroup X → Base Y →* MulAut RankFour) :=
  (∀ w, Group.IsFinitelyPresented (GroupOf (ρ w)) ∧ Group.ResiduallyFinite (GroupOf (ρ w)) ∧
    NoTorsion (GroupOf (ρ w))) ∧
  ∀ s t, Nonempty (Hat (GroupOf (ρ s)) ≅ Hat (GroupOf (ρ t))) ∧
    (Nonempty (GroupOf (ρ s) ≃* GroupOf (ρ t)) ↔ π s = π t) ∧
    (AbstractComm (GroupOf (ρ s)) (GroupOf (ρ t)) ↔ π s = π t)

namespace Line

def vec {K : Type} (x y : K) : Fin 2 → K := fun i => if i = 0 then x else y
end Line
abbrev Signed := ℕ × ℕ
abbrev Coordinates := Signed × Signed

def val (x : Signed) : ℤ := x.1 - (x.2 : ℤ)
def read (p : Coordinates) : Plane := .ofAdd (Line.vec (val p.1) (val p.2))
def read4 (p : Coordinates × Coordinates) : RankFour := (read p.1, read p.2)
abbrev Code := Coordinates × Coordinates

/-- Section 2. A finitely presented overgroup without finite quotients and with a marker. -/
theorem invisible_overgroup (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : Infinite K)
      (i : G →* K) (z : K), Function.Injective i ∧ z⁻¹ ≠ z ∧ Invisible K := by
  sorry

/-- Section 3. Rigidity of integral intertwiners on finite-index subgroups. -/
theorem rigid_action (Y : Type) [Finite Y] (hy : 3 ≤ Nat.card Y) :
    ∃ σ : FreeGroup Y →* MulAut Plane, Special σ ∧ Rigid σ := by
  sorry

/-- Theorem A. Primitive recursive encoding of the word problem of any finite presentation. -/
theorem encode_words {n : ℕ} (S : Set (FreeGroup (Fin n))) [Finite S] :
    ∃ (Y : Type) (_ : Finite Y) (m : ℕ) (_ : Base Y ≃* FreeGroup (Fin m))
      (ρ : FreeGroup (Fin n) → Base Y →* MulAut RankFour),
      FiniteRecipe ρ ∧ Classifies (PresentedGroup.mk S) ρ ∧
      ∀ b : Base Y, ∀ p : RankFour, ∃ f : List (Fin n × Bool) → Code,
        Primrec f ∧ ∀ w, read4 (f w) = ρ (FreeGroup.mk w) b p := by
  sorry

namespace Machine

def Universal (E : ℕ → ℕ → Prop) :=
  Equivalence E ∧ REPred (fun p : ℕ × ℕ => E p.1 p.2) ∧
  ∀ D : ℕ → ℕ → Prop, Equivalence D → REPred (fun p : ℕ × ℕ => D p.1 p.2) →
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ i j, D i j ↔ E (f i) (f j)

def WordModel (E : ℕ → ℕ → Prop) :=
  ∃ (n : ℕ) (S : Set (FreeGroup (Fin n))) (_ : Finite S) (w : ℕ → List (Fin n × Bool)),
    Primrec w ∧ ∀ i j, PresentedGroup.mk S (FreeGroup.mk (w i)) =
      PresentedGroup.mk S (FreeGroup.mk (w j)) ↔ E i j
abbrev Words (n : ℕ) := List (Fin n × Bool)
def relations {n : ℕ} (r : List (Words n)) := FreeGroup.mk '' {x | x ∈ r}

def Printed (X : ℕ → Type) [∀ i, Group (X i)] :=
  ∃ (n : ℕ) (r : ℕ → List (Words n)), Primrec r ∧
    ∀ i, Nonempty (PresentedGroup (relations (r i)) ≃* X i)

def Matrices {B : Type} [Group B] (ρ : ℕ → B →* MulAut RankFour) :=
  ∀ b : B, ∀ p : RankFour, ∃ f : ℕ → Code,
    Primrec f ∧ ∀ i, read4 (f i) = ρ i b p
abbrev Split {B : Type} [Group B] (ρ : B →* MulAut RankFour) :=
  SemidirectProduct RankFour B ρ

def Blocks {B : Type} [Group B] (ρ : ℕ → B →* MulAut RankFour) :=
  ∀ i b, ∃ A C : MulAut Plane,
    (∀ x y, area (A x) (A y) = area x y) ∧ (∀ x y, area (C x) (C y) = area x y) ∧
    ρ i b = MulEquiv.prodCongr A C

def Fibre {B : Type} [Group B] (E : ℕ → ℕ → Prop) (ρ : ℕ → B →* MulAut RankFour) :=
  Blocks ρ ∧ Matrices ρ ∧ Printed (fun i => Split (ρ i)) ∧
  (∀ i, Group.IsFinitelyPresented (Split (ρ i)) ∧ Group.ResiduallyFinite (Split (ρ i)) ∧
    NoTorsion (Split (ρ i))) ∧
  ∀ i j, Nonempty (Hat (Split (ρ i)) ≅ Hat (Split (ρ j))) ∧
    (Nonempty (Split (ρ i) ≃* Split (ρ j)) ↔ E i j) ∧
    (AbstractComm (Split (ρ i)) (Split (ρ j)) ↔ E i j)

def FreeFamily (E : ℕ → ℕ → Prop) :=
  ∃ (Y : Type) (_ : Finite Y) (m : ℕ) (_ : Base Y ≃* FreeGroup (Fin m))
    (ρ : ℕ → Base Y →* MulAut RankFour), Fibre E ρ
end Machine

/-- Every c.e. equivalence relation is equality on a primitive recursive sequence of
words in a finitely presented group. -/
theorem all_word_problems (E : ℕ → ℕ → Prop) (e : Equivalence E)
    (h : REPred (fun p : ℕ × ℕ => E p.1 p.2)) : Machine.WordModel E := by
  sorry

/-- Theorem A. One universal c.e. equivalence relation, one free rank and one
profinite genus. Both the monodromy and the relator lists are primitive recursive. -/
theorem theorem_A : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧ Machine.FreeFamily E := by
  sorry

namespace Surface

open FreeGroup
variable {Y : Type}
abbrev Piece (Y : Type) := FreeGroup (Y ⊕ Y)

def x (i : Y) : Piece Y := of (.inl i)
def y (i : Y) : Piece Y := of (.inr i)
def handle (i : Y) := x i * y i * (x i)⁻¹ * (y i)⁻¹

def rim (l : List Y) := (l.map handle).prod

def kill (Y : Type) : Piece Y →* FreeGroup Y :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

open Monoid Machine

def Presentation (l : List Y) {H : Type} [Group H] (p : H →* Base Y) :=
  ∃ q : Double (Piece Y) →* H, Function.Surjective q ∧
    q.ker = Subgroup.normalClosure {Coprod.inl (rim l) * (Coprod.inr (rim l))⁻¹} ∧
    (∀ a, p (q (Coprod.inl a)) = Coprod.inl (kill Y a)) ∧
    ∀ a, p (q (Coprod.inr a)) = Coprod.inr (kill Y a)

def Both (E : ℕ → ℕ → Prop) :=
  ∃ (Y : Type) (_ : Finite Y) (l : List Y) (_ : Base Y ≃* FreeGroup (Fin (2 * l.length)))
    (ρ : ℕ → Base Y →* MulAut RankFour) (H : Type) (_ : Group H) (p : H →* Base Y),
    l ≠ [] ∧ l.Nodup ∧ (∀ i, i ∈ l) ∧ Presentation l p ∧ Function.Surjective p ∧
    Fibre E ρ ∧ Fibre E (fun i => (ρ i).comp p)
end Surface

/-- Theorem B, group assertion. The same actions work on the free base and via
the handlebody projection. Even a single fixed member has undecidable class. -/
theorem theorem_B_groups : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧ Surface.Both E ∧
    ∃ k : ℕ, ¬ ComputablePred (E k) := by
  sorry

/-- The linearity assertion following Theorem A. -/
theorem affine_embedding {Y : Type} [Finite Y] {ρ : ℕ → Base Y →* MulAut RankFour}
    (h : Machine.Blocks ρ) (k : ℕ) :
    ∃ j : Machine.Split (ρ k) →* Matrix.SpecialLinearGroup (Fin 7) ℤ, Function.Injective j := by
  sorry
abbrev Z := Multiplicative ℤ
abbrev Ext {W A : Type} [Group W] [CommGroup A] (α : W →* MulAut A) := SemidirectProduct A W α

def point (G : Type) [Group G] : G →* Hat G := (eta (GrpCat.of G)).hom

namespace FreeBase
abbrev BaseK (Y K : Type) [Group K] := Coprod (Base Y) K
end FreeBase

namespace Dilation

open FreeBase Machine
abbrev odd : ℕ := 105
abbrev q : ℕ := 2 * odd

structure Localized {A : Type} [CommGroup A] (j : RankFour →* A) : Prop where
  inj : Function.Injective j
  clear (a : A) : ∃ n : ℕ, ∃ x, a ^ (q ^ n) = j x
  roots : Function.Surjective (fun a : A => a ^ q)
abbrev Torus := Z × Z

def first : Torus := (.ofAdd 1,1)
def second : Torus := (1,.ofAdd 1)

def Scales {A : Type} [CommGroup A] (d : Torus →* MulAut A) :=
  (∀ a, d first a = a ^ 2) ∧ (∀ a, d second a = a ^ odd)

def Indecomposable (G : Type) [Group G] :=
  ∀ (U : Subgroup G) [U.FiniteIndex] (H L : Type) [Group H] [Group L],
    (H × L ≃* U) → Subsingleton H ∨ Subsingleton L

def Matched {G H : Type} [Group G] [Group H] (e : Hat G ≅ Hat H)
    (U : Subgroup H) (g : G) :=
  e.hom (point G g) ∈ closure (point H '' (U : Set H))
abbrev Delta {K : Type} [Group K] (δ : Torus →* MulAut K) := SemidirectProduct K Torus δ

def change {W A : Type} [Group W] [CommGroup A] (α β : W →* MulAut A)
    (c : W ≃* W) (x : Ext α) : Ext β := ⟨x.left,c x.right⟩

def Diagrams {A P D : Type} [CommGroup A] [Group P] [Group D] (q : P →* D)
    (α β : P →* MulAut A) :=
  ∃ e : Hat (Ext α) ≅ Hat (Ext β),
    (∀ (W : Subgroup D) [W.FiniteIndex] (g : Ext α),
      Matched e (W.comap (q.comp SemidirectProduct.rightHom)) g ↔ q g.right ∈ W) ∧
    ∀ (I : Type) [Finite I] (U : I → Subgroup (Ext β)) [∀ i, (U i).FiniteIndex],
      ∃ b : P ≃* P, (∀ v, q (b v) = q v) ∧
        ∀ i, (∀ g, Matched e (U i) g ↔ change α β b g ∈ U i) ∧
          ∀ g h, change α β b (g*h) * (change α β b g * change α β b h)⁻¹ ∈ (U i).normalCore

def Groups {A P D : Type} [CommGroup A] [Group P] [Group D] (E : ℕ → ℕ → Prop)
    (q : P →* D) (α : ℕ → P →* MulAut A) :=
  Printed (fun i => Ext (α i)) ∧
  (∀ i, Group.IsFinitelyPresented (Ext (α i)) ∧ Group.ResiduallyFinite (Ext (α i)) ∧
    NoTorsion (Ext (α i)) ∧ Indecomposable (Ext (α i)) ∧
    (∃ w, ∀ a, α i w a = a^2) ∧
    ∃ s : D →* Ext (α i), ∀ x, q (s x).right = x) ∧
  ∀ i j, Diagrams q (α i) (α j) ∧
    (Nonempty (Ext (α i) ≃* Ext (α j)) ↔ E i j) ∧
    (AbstractComm (Ext (α i)) (Ext (α j)) ↔ E i j)

def Retracts (E : ℕ → ℕ → Prop) :=
  ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (ρ : ℕ → Base Y →* MulAut RankFour)
    (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A)
    (j : RankFour →* A) (d : Torus →* MulAut A),
    Fibre E ρ ∧ Localized j ∧ Scales d ∧
    ∀ (K : Type) [Group K] [Group.IsFinitelyPresented K] [Group.ResiduallyFinite K],
      NoTorsion K → ∀ δ : Torus →* MulAut K,
      ∃ (τ : Torus →* MulAut (BaseK Y K))
        (p : SemidirectProduct (BaseK Y K) Torus τ →* Base Y)
        (q : SemidirectProduct (BaseK Y K) Torus τ →* Delta δ)
        (α : ℕ → SemidirectProduct (BaseK Y K) Torus τ →* MulAut A),
        (∀ z b, τ z (Coprod.inl b) = Coprod.inl b) ∧
        (∀ z k, τ z (Coprod.inr k) = Coprod.inr (δ z k)) ∧
        (∀ x, p x = Coprod.lift (MonoidHom.id _) 1 x.left) ∧
        (∀ x, q x = ⟨Coprod.lift 1 (MonoidHom.id _) x.left,x.right⟩) ∧
        (∀ i g x, α i g (j x) = d g.right (j (ρ i (p g) x))) ∧ Groups E q α
end Dilation

/-- Sections 10–13. Classification, virtual direct indecomposability, split
retractions and simultaneous matching on finite diagrams for the dilated groups. -/
theorem dilated_retracts : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧
    Surface.Both E ∧ Dilation.Retracts E := by
  sorry

namespace Bounded
abbrev C (G : Type) := List G → ℝ

variable {G D : Type}

def tailAt (f : C G) (x : G) : C G := fun l => f (x::l)

def diff (f : C G) : C G
  | [] => 0
  | x::l => f l - diff (tailAt f x) l

def pull (p : G → D) (f : C D) : C G := fun l => f (l.map p)

def cup (n : ℕ) (f g : C G) : C G := fun l => f (l.take (n+1)) * g (l.drop n)

def HasBound (f : C G) (n : ℕ) (c : ℝ) :=
  ∀ l, l.length = n → |f l| ≤ c

def Good (f : C G) := ∀ n : ℕ, ∃ c : ℝ, HasBound f n c

def Invariant [Group G] (U : Subgroup G) (f : C G) :=
  ∀ x ∈ U, pull (x * ·) f = f

variable [Group G] [Group D]

def trace (r : List G) (f : C G) : C G := fun l => (r.map (fun x => pull (x*·) f l)).sum

def IsometricComparison (p : G →* D) :=
  Function.Surjective p ∧
  (∀ f : C G, diff (diff f) = 0) ∧
  (∀ f, pull p (diff f) = diff (pull p f)) ∧
  (∀ n f g, pull p (cup n f g) = cup n (pull p f) (pull p g)) ∧
  (∀ r f, trace r (pull p f) = pull p (trace (r.map p) f)) ∧
  (∀ f n c, HasBound (pull p f) n c ↔ HasBound f n c) ∧
  (∀ (U : Subgroup D) f, Invariant (U.comap p) (pull p f) ↔ Invariant U f) ∧
  ∃ down : C G → C D, ∃ K : C G → C G,
    (∀ f, down (pull p f) = f) ∧
    (∀ f n c, HasBound f n c → HasBound (down f) n c) ∧
    (∀ f n c, HasBound f (n+1) c → HasBound (K f) n (n*c)) ∧
    (∀ f, K f [] = 0) ∧
    (∀ (U : Subgroup D) f, Good f → Invariant (U.comap p) f → Invariant U (down f)) ∧
    (∀ U f, Invariant U f → Invariant U (K f)) ∧
    (∀ f g, Good f → Good g → down (f-g) = down f - down g) ∧
    (∀ f g, Good f → Good g → K (f-g) = K f - K g) ∧
    (∀ f, Good f → down (diff f) = diff (down f)) ∧
    (∀ f, Good f → diff (K f) + K (diff f) = pull p (down f) - f)

variable {I : Type}

def Cochain (U : Subgroup G) (f : C G) :=
  Good f ∧ Invariant U f ∧ f [] = 0

def Cone (U : Subgroup G) (V : I → Subgroup G) (f : C G) (b : I → C G) :=
  Cochain U f ∧ (∀ i, Cochain (V i) (b i)) ∧ ∀ n, ∃ c, ∀ i, HasBound (b i) n c

def Closed (U : Subgroup G) (V : I → Subgroup G) (f : C G) (b : I → C G) :=
  Cone U V f b ∧ diff f = 0 ∧ ∀ i, diff (b i) = f

def Exact (U : Subgroup G) (V : I → Subgroup G) (f : C G) (b : I → C G) :=
  ∃ g a, Cone U V g a ∧ diff g = f ∧ ∀ i, g - diff (a i) = b i

def Relative (p : G →* D) :=
  ∀ (T : Type) (U : Subgroup D) (V : T → Subgroup D), (∀ i, V i ≤ U) →
    let W := U.comap p
    let Z := fun i => (V i).comap p
    (∀ f b, Closed W Z (pull p f) (fun i => pull p (b i)) ↔ Closed U V f b) ∧
    (∀ f b, Exact W Z (pull p f) (fun i => pull p (b i)) ↔ Exact U V f b) ∧
    (∀ f b, Closed W Z f b →
      ∃ g a, Closed U V g a ∧ Exact W Z (pull p g - f) (fun i => pull p (a i) - b i) ∧
        (∀ n c, HasBound f n c → HasBound g n c) ∧
        ∀ n c i, HasBound (b i) n c → HasBound (a i) n c)
end Bounded

namespace Dilation
open CategoryTheory Bounded
variable {G H I D P A : Type} [Group G] [Group H] [Group D] [Group P] [CommGroup A]

def Common (e : Hat G ≅ Hat H) (U : I → Subgroup H) :=
  ∃ (R : Type) (_ : Group R) (p : G →* R) (p' : H →* R) (V : I → Subgroup R),
    IsometricComparison p ∧ IsometricComparison p' ∧ Relative p ∧ Relative p' ∧
    ∀ i, (V i).FiniteIndex ∧ ((V i).comap p).FiniteIndex ∧ (U i = (V i).comap p') ∧
      ∀ g, Matched e (U i) g ↔ g ∈ (V i).comap p

def BoundedDiagrams (q : P →* D) (α β : P →* MulAut A) :=
  ∃ e : Hat (Ext α) ≅ Hat (Ext β),
    (∀ (I : Type) (W : I → Subgroup D) [∀ i, (W i).FiniteIndex],
      Common e (fun i => (W i).comap (q.comp SemidirectProduct.rightHom))) ∧
    ∀ (I : Type) [Finite I] (U : I → Subgroup (Ext β)) [∀ i, (U i).FiniteIndex],
      Common e U
end Dilation

/-- Section 5. Contractive descent and relative comparison for any indexed
family pulled back along a surjection with abelian kernel. -/
theorem abelian_inflation {G D : Type} [Group G] [Group D] (p : G →* D)
    (hp : Function.Surjective p) (h : ∀ x y : p.ker, x*y = y*x) :
    Bounded.IsometricComparison p ∧ Bounded.Relative p := by
  sorry

/-- Sections 5 and 13. One common comparison per finite diagram and
a simultaneous comparison on all pullbacks from the retract. -/
theorem bounded_diagrams {A P D : Type} [CommGroup A] [Group P] [Group D]
    {q : P →* D} {α β : P →* MulAut A} (h : Dilation.Diagrams q α β) :
    Dilation.BoundedDiagrams q α β := by
  sorry

namespace Surface
open Monoid Machine ProfiniteFibres.Dilation

def Compared (E : ℕ → ℕ → Prop) :=
  ∃ (Y : Type) (_ : Finite Y) (l : List Y) (_ : Base Y ≃* FreeGroup (Fin (2 * l.length)))
    (ρ : ℕ → Base Y →* MulAut RankFour) (H : Type) (_ : Group H) (p : H →* Base Y),
    l ≠ [] ∧ l.Nodup ∧ (∀ i, i ∈ l) ∧ Presentation l p ∧ Function.Surjective p ∧
    Fibre E ρ ∧ Fibre E (fun i => (ρ i).comp p) ∧
    ∀ i j, BoundedDiagrams (1 : Base Y →* Unit) (ρ i) (ρ j) ∧
      BoundedDiagrams (1 : H →* Unit) ((ρ i).comp p) ((ρ j).comp p)
end Surface

/-- The same universal relation and actions in A and B admit bounded ring
comparisons on any finite diagram of covers. -/
theorem compared_families : ∃ E, Machine.Universal E ∧ Surface.Compared E := by
  sorry

namespace Bounded
variable {G H D : Type} [Group G] [Group D] [Group H]

def Homogeneous (U : Subgroup G) (f : G → ℝ) (c : ℝ) :=
  (∀ x ∈ U, ∀ n : ℕ, f (x^n) = n * f x) ∧
  (∀ x ∈ U, ∀ y ∈ U, |f (x*y) - f x - f y| ≤ c)

variable {I : Type} [Fintype I]

def Values (U : Subgroup G) (x : I → G) (s : I → ℝ) (c : ℝ) : Set ℝ :=
  {v | ∃ f, Homogeneous U f c ∧ v = ∑ i, s i * f (x i)}

def Null (U : Subgroup G) (x : I → G) (s : I → ℝ) := Values U x s 0 = {0}

def scl (U : Subgroup G) (x : I → G) (s : I → ℝ) :=
  sSup (Values U x s 1) / 2

def triple (a x y : G) := a * (x⁻¹*y) * a⁻¹ * (x⁻¹*y)⁻¹

def Preserves (U : Subgroup G) (V : Subgroup H) (e : G ≃ H) :=
  (∀ x, x ∈ U ↔ e x ∈ V) ∧
  (∀ f c, Homogeneous V f c ↔ Homogeneous U (f ∘ e) c) ∧
  (∀ (T : Type) [Fintype T] (x : T → G) (s : T → ℝ),
    (∀ i, x i ∈ U) → (∀ c, Values U x s c = Values V (e ∘ x) s c) ∧
    (Null U x s ↔ Null V (e ∘ x) s) ∧ scl U x s = scl V (e ∘ x) s) ∧
  ∀ a ∈ U, ∀ x ∈ U, ∀ y ∈ U,
    scl U (fun _ : Unit => triple a x y) (fun _ => 1) =
      scl V (fun _ : Unit => triple (e a) (e x) (e y)) (fun _ => 1)
end Bounded

namespace Dilation
open CategoryTheory Bounded
variable {G H I D P A : Type} [Group G] [Group H] [Group D] [Group P] [CommGroup A]

def ChainDiagrams (G H : Type) [Group G] [Group H] :=
  ∃ e : Hat G ≅ Hat H, ∀ (I : Type) [Finite I]
    (V : I → Subgroup H) [∀ i, (V i).FiniteIndex],
    Common e V ∧ ∃ (U : I → Subgroup G) (f : G ≃ H), ∀ i,
      (U i).FiniteIndex ∧ (∀ x, x ∈ U i ↔ Matched e (V i) x) ∧ Preserves (U i) (V i) f
end Dilation

/-- Sections 5 and 13, dual stable commutator length. The same bijection
works for every member of any prescribed finite diagram. -/
theorem chain_diagrams {A P D : Type} [CommGroup A] [Group P] [Group D]
    {E : ℕ → ℕ → Prop} {α : ℕ → P →* MulAut A} {q : P →* D}
    (h : Dilation.Groups E q α) (i j : ℕ) :
    Dilation.ChainDiagrams (Ext (α i)) (Ext (α j)) := by
  sorry

namespace Tower
def Farber {G : Type} [Group G] (V : ℕ → Subgroup G) :=
  V 0 = ⊤ ∧ Antitone V ∧ (∀ n, (V n).FiniteIndex) ∧
    ∀ x : G, x ≠ 1 → ∃ n, ∀ m ≥ n, ∀ g : G, g*x*g⁻¹ ∉ V m

def Uniform {A : Type} [CommGroup A] (U : Subgroup A) :=
  ∀ (f : MulAut A) x, x ∈ U → f x ∈ U

section
open Filter SemidirectProduct ProfiniteFibres.Dilation
variable {A B : Type} [CommGroup A] [Group B] (α : B →* MulAut A)

def slice {U : Subgroup A} (h : Uniform U) (V : Subgroup B) : Subgroup (Ext α) where
  carrier := {x | x.left ∈ U ∧ x.right ∈ V}
  one_mem' := ⟨U.one_mem,V.one_mem⟩
  mul_mem' {x _y} hx hy := ⟨U.mul_mem hx.1 (h (α x.right) _ hy.1),V.mul_mem hx.2 hy.2⟩
  inv_mem' {x} hx := ⟨h (α x.right⁻¹) _ (U.inv_mem hx.1),V.inv_mem hx.2⟩

end

open Filter SemidirectProduct CategoryTheory ProfiniteFibres.Dilation Bounded
variable {A B D : Type} [CommGroup A] [Group B] [Group D]

def Approximates {A B D : Type} [CommGroup A] [Group B] [Group D] (q : B →* D)
    (α β : B →* MulAut A) (e : Hat (Ext α) ≅ Hat (Ext β)) :=
  ∀ (I : Type) [Finite I] (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex],
    ∃ b : B ≃* B, (∀ v, q (b v) = q v) ∧
      ∀ i, (∀ g, Matched e (L i) g ↔ change α β b g ∈ L i) ∧
        ∀ g h, change α β b (g*h) * (change α β b g * change α β b h)⁻¹ ∈ (L i).normalCore

def Joint (q : B →* D) (α β : B →* MulAut A) {U : ℕ → Subgroup A}
    (hu : ∀ i, Uniform (U i)) (V : ℕ → Subgroup B) :=
  ∃ e : Hat (Ext α) ≅ Hat (Ext β),
    (∀ m n (W : Subgroup D) [W.FiniteIndex] (g : Ext α),
      Matched e (slice β (hu m) (V n ⊓ W.comap q)) g ↔
        g ∈ slice α (hu m) (V n ⊓ W.comap q)) ∧ Approximates q α β e ∧
    ∀ (I : Type) [Finite I] (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex],
      Common e L ∧ ∃ (M : I → Subgroup (Ext α)) (f : Ext α ≃ Ext β), ∀ i,
        (M i).FiniteIndex ∧ (∀ x, x ∈ M i ↔ Matched e (L i) x) ∧ Preserves (M i) (L i) f

def Towers (q : B →* D) (α : ℕ → B →* MulAut A) :=
  ∃ (U : ℕ → Subgroup A) (V : ℕ → Subgroup B) (h : ∀ i, Uniform (U i)),
    Farber U ∧ Farber V ∧ (∀ i, Farber (fun n => slice (α i) (h n) (V n))) ∧
    ∀ i j, Joint q (α i) (α j) h V

def Prescribed (E : ℕ → ℕ → Prop) :=
  ∃ (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A) (j : RankFour →* A), Localized j ∧
    ∀ (K : Type) [Group K] [Group.IsFinitelyPresented K] [Group.ResiduallyFinite K],
      NoTorsion K → ∀ δ : Torus →* MulAut K,
      ∃ (B : Type) (_ : Group B) (q : B →* Delta δ) (α : ℕ → B →* MulAut A),
        Groups E q α ∧ Towers q α
end Tower

/-- Sections 11 and 13. One tower per group, with eventual absence of fixed
cosets. Each comparison matches all levels and all pullbacks from the retract. -/
theorem farber_towers : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧
    Surface.Both E ∧ Tower.Prescribed E := by
  sorry

namespace Bounded
variable {G D : Type} [Group G] [Group D]
def Projection (r : G →* G) :=
  (∀ x, r (r x) = r x) ∧ ∀ x y, r x = 1 → r y = 1 → x*y = y*x

def inducedMap (r : G →* D) (U : Subgroup G) (V : Subgroup D)
    (h : ∀ x ∈ U, r x ∈ V) : U →* V :=
  (r.comp U.subtype).codRestrict V (fun x => h _ x.property)

def SectionComparison (r : G →* G) :=
  ∀ (I : Type) (U : I → Subgroup G) (h : ∀ i x, x ∈ U i → r x ∈ U i)
    (f : C G) (b : ∀ i, C (U i)), Cochain ⊤ f → diff f = 0 →
    (∀ i, Cochain ⊤ (b i)) → (∀ i, diff (b i) = pull (U i).subtype f) →
    (∀ n, ∃ c, ∀ i, HasBound (b i) n c) →
    ∃ (g : C G) (a : ∀ i, C (U i)), Cochain ⊤ g ∧ (∀ i, Cochain ⊤ (a i)) ∧
      (∀ n, ∃ c, ∀ i, HasBound (a i) n c) ∧ diff g = f - pull r f ∧
      ∀ i, pull (U i).subtype g - diff (a i) =
        b i - pull (inducedMap r (U i) (U i) (h i)) (b i)

def Compatible (r : G →* G) :=
  SectionComparison r ∧ ∀ (U : Subgroup G) (h : ∀ x ∈ U, r x ∈ U),
    SectionComparison (inducedMap r U U h)

def Contractive (p : G →* D) :=
  (∀ f, Cochain ⊤ f → Cochain ⊤ (pull p f)) ∧
  (∀ f n c, HasBound f n c → HasBound (pull p f) n c) ∧
  (∀ f, pull p (diff f) = diff (pull p f)) ∧
  (∀ n f g, pull p (cup n f g) = cup n (pull p f) (pull p g)) ∧
  ∀ (U : Subgroup G) (V : Subgroup D) (h : ∀ x ∈ U, p x ∈ V) f,
    pull (inducedMap p U V h) (pull V.subtype f) = pull U.subtype (pull p f)

def Reps (U V : Subgroup G) (R : Finset G) :=
  (∀ a ∈ R, a ∈ V) ∧ (∀ x ∈ V, ∃ a ∈ R, x*a⁻¹ ∈ U) ∧
  (∀ x ∈ R, ∀ y ∈ R, x*y⁻¹ ∈ U → x = y)

def transfer (R : Finset G) (f : C G) : C G :=
  fun l => ∑ x ∈ R, pull (x*·) f l
end Bounded

namespace Tower
open Filter SemidirectProduct CategoryTheory ProfiniteFibres.Dilation Bounded
variable {A B D : Type} [CommGroup A] [Group B] [Group D]

def Sections (α β : B →* MulAut A) :=
  IsometricComparison (rightHom (φ:=α)) ∧ IsometricComparison (rightHom (φ:=β)) ∧
  ∃ (f : Ext α →* Ext β) (g : Ext β →* Ext α),
    Contractive f ∧ Contractive g ∧ Compatible (g.comp f) ∧ Compatible (f.comp g) ∧
    ∀ (U : Subgroup A) (h : Uniform U) (V : Subgroup B),
      (∀ x ∈ slice α h V, f x ∈ slice β h V) ∧
      (∀ y ∈ slice β h V, g y ∈ slice α h V) ∧
      (∀ x : Ext α, f x = ⟨1,x.right⟩) ∧ (∀ y : Ext β, g y = ⟨1,y.right⟩)

def ProductTransfer (α : B →* MulAut A) :=
  ∀ (U U' : Subgroup A) [U'.FiniteIndex] (h : Uniform U) (h' : Uniform U')
    (V V' : Subgroup B) [V'.FiniteIndex], U' ≤ U → V' ≤ V →
    (∃ R, Reps U' U R) ∧ (∃ S, Reps V' V S) ∧
    ∀ R S, Reps U' U R → Reps V' V S →
      ∃ T, Reps (slice α h' V') (slice α h V) T ∧
        ∀ f, transfer T (pull (rightHom (φ:=α)) f) =
          R.card • pull (rightHom (φ:=α)) (transfer S f)
end Tower

/-- Sections 5 and 13. One comparison on every split level of the tower,
with a uniform primitive on the relative cone for arbitrary subfamilies. -/
theorem split_comparisons {A B : Type} [CommGroup A] [Group B] (α β : B →* MulAut A) :
    Tower.Sections α β ∧ Tower.ProductTransfer α ∧ Tower.ProductTransfer β := by
  sorry

namespace Euler
def boundary (G : Type) [Group G] : (G × G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun p : G × G =>
    Finsupp.single (p.1*p.2) 1 - Finsupp.single p.1 1 - Finsupp.single p.2 1)

def toReal (G : Type) : (G × G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℝ) :=
  Finsupp.linearCombination ℤ (fun p : G × G => Finsupp.single p 1)

def faces (G : Type) [Group G] : (G × G × G →₀ ℝ) →ₗ[ℝ] (G × G →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun p : G × G × G =>
    Finsupp.single (p.1,p.2.1) 1 + Finsupp.single (p.1*p.2.1,p.2.2) 1 -
      Finsupp.single (p.2.1,p.2.2) 1 - Finsupp.single (p.1,p.2.1*p.2.2) 1)

def Positive (G : Type) [Group G] :=
  ∃ (z : G × G →₀ ℤ) (ε : ℝ), boundary G z = 0 ∧ 0 < ε ∧
    ∀ t : G × G × G →₀ ℝ,
      let w := toReal G z + faces G t
      ε ≤ ∑ p ∈ w.support, |w p|

open ProfiniteFibres.Dilation Machine

def DFamily (E : ℕ → ℕ → Prop) :=
  ∃ (K : Type) (_ : Group K) (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A)
    (j : RankFour →* A) (B : Type) (_ : Group B)
    (q : B →* Delta (1 : Torus →* MulAut K)) (α : ℕ → B →* MulAut A),
    Localized j ∧ Groups E q α ∧ Tower.Towers q α ∧
    ∀ i (U : Subgroup (Ext (α i))) [U.FiniteIndex], Positive U
end Euler

/-- Theorem D, positivity on every finite cover in the family with a
surface retract. The integral two-cycle is measured against all real boundaries. -/
theorem positive_surface_covers : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧
    Surface.Both E ∧ Tower.Prescribed E ∧ Euler.DFamily E := by
  sorry

def down {W A : Type} [Group W] [CommGroup A] {α : W →* MulAut A} (K : Subgroup (Ext α)) :
    K →* W := SemidirectProduct.rightHom.comp K.subtype

namespace Ordinary
variable {X Y G M : Type} [Group G] [AddCommGroup M]
abbrev Raw (X M : Type) := List X → M

def head (x : X) (f : Raw X M) : Raw X M := fun l => f (x::l)

def dx (f : Raw X M) : Raw X M
  | [] => 0
  | x::l => f l - dx (head x f) l

def Pure (n : ℕ) (f : Raw X M) := ∀ l : List X, l.length ≠ n → f l = 0

def pre (p : X → Y) (f : Raw Y M) : Raw X M := fun l => f (l.map p)

def crop (n : ℕ) (f : Raw X M) : Raw X M := fun l => if l.length = n then f l else 0
def Invariant (f : Raw G M) := ∀ a : G, pre (a * ·) f = f

def Cycle (n : ℕ) (f : Raw G M) := Pure (n+1) f ∧ Invariant f ∧ dx f = 0

def Exact (n : ℕ) (f : Raw G M) := ∃ g, Pure n g ∧ Invariant g ∧ g [] = 0 ∧ dx g = f

def OrdinaryComparison {G D : Type} [Group G] [Group D] (p : G →* D)
    (M : Type) [AddCommGroup M] :=
  ∀ n : ℕ, (∀ f : Raw G M, Cycle n f →
    ∃ b : Raw D M, Cycle n b ∧ Exact n (f - pre p b)) ∧
  (∀ g : Raw D M, Cycle n g → Exact n (pre p g) → Exact n g)

namespace Chains
abbrev C (G R : Type) [CommRing R] := List G →₀ R

def norm {G : Type} [Group G] : List G → List G
  | [] => []
  | a::l => (a::l).map (a⁻¹ * ·)

def simplex {G : Type} [Group G] (R : Type) [CommRing R] (n : ℕ) : Raw G (C G R) :=
  crop (n+1) (fun l => Finsupp.single (norm l) 1)

def proj {G : Type} [Group G] (R : Type) [CommRing R] (n : ℕ) : C G R →ₗ[R] C G R :=
  Finsupp.linearCombination R (simplex R n)

def bd {G : Type} [Group G] (R : Type) [CommRing R] : ℕ → C G R →ₗ[R] C G R
  | 0 => 0
  | n+1 => Finsupp.linearCombination R (dx (simplex R n))

def push {G D : Type} [Group G] [Group D] (R : Type) [CommRing R] (p : G →* D) :
    C G R →ₗ[R] C D R := Finsupp.linearCombination R (fun l => Finsupp.single (l.map p) 1)

def Closed {G R : Type} [Group G] [CommRing R] (n : ℕ) (z : C G R) :=
  proj R n z = z ∧ bd R n z = 0

def HomologyComparison {G D : Type} [Group G] [Group D] (p : G →* D)
    (R : Type) [CommRing R] :=
  ∀ n : ℕ, (∀ z : C G R, Closed n z → Closed n (push R p z)) ∧
    (∀ y : C G R, push R p (bd R (n+1) y) = bd R (n+1) (push R p y)) ∧
    (∀ z : C G R, Closed n z → (∃ y, bd R (n+1) y = push R p z) → ∃ y, bd R (n+1) y = z) ∧
    (∀ w : C D R, Closed n w → ∃ z y, Closed n z ∧ bd R (n+1) y = w - push R p z)

def mass {G : Type} (z : C G ℝ) := ∑ x ∈ z.support, |z x|

def Isometry {G D : Type} [Group G] [Group D] (p : G →* D) :=
  ∀ n : ℕ, ∀ z : C G ℝ, Closed n z → ∀ c : ℝ,
    (∀ y : C G ℝ, c ≤ mass (z + bd ℝ (n+1) y)) ↔
    (∀ y : C D ℝ, c ≤ mass (push ℝ p z + bd ℝ (n+1) y))
end Chains
abbrev forget {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
    (U : Subgroup (Ext α)) := (down U).rangeRestrict

open Chains
def RealComparison {G D : Type} [Group G] [Group D] (p : G →* D) :=
  Bounded.IsometricComparison p ∧ Isometry p ∧
  OrdinaryComparison p ℚ ∧ OrdinaryComparison p ℝ ∧
  HomologyComparison p ℚ ∧ HomologyComparison p ℝ

def IntegralComparison {G D : Type} [Group G] [Group D] (p : G →* D) :=
  HomologyComparison p ℤ ∧ ∀ (M : Type) [AddCommGroup M], OrdinaryComparison p M

def Projected {A B : Type} [CommGroup A] [Group B] (α : B →* MulAut A) (w : B) :=
  ∀ (U : Subgroup (Ext α)) [U.FiniteIndex], RealComparison (forget U) ∧
    (w ∈ (down U).range → IntegralComparison (forget U))
end Ordinary

namespace Ordinary
def over {G D : Type} [Group G] [Group D] (p : G →* D) (V : Subgroup D) :
    V.comap p →* V := (p.comp (V.comap p).subtype).codRestrict V (fun g => g.property)

namespace Chains
def Order {G : Type} [Group G] (n k : ℕ) (z : C G ℤ) :=
  Closed n z ∧ ∀ l : ℕ, (∃ y, bd ℤ (n+1) y = l • z) ↔ k ∣ l

def Detected {G D : Type} [Group G] [Group D] (p : G →* D) (n k : ℕ) :=
  ∃ z, Order n k z ∧ push ℤ p z = 0

def CyclicTorsion {G D : Type} [Group G] [Group D] (p : G →* D) :=
  ∀ l : ℕ, l.Prime → l.Coprime 210 → ∀ k : ℕ, k ≠ 0 →
    ∃ χ : D →* (ZMod (l^k))ˣ, χ.ker.FiniteIndex ∧ IsCyclic (D ⧸ χ.ker) ∧
      (χ.ker.comap p).FiniteIndex ∧ Detected (over p χ.ker) 4 (l^k)
end Chains
end Ordinary

namespace Tower
open ProfiniteFibres.Dilation
def ProjectedFamilies (E : ℕ → ℕ → Prop) :=
  ∃ (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A) (j : RankFour →* A), Localized j ∧
    ∀ (K : Type) [Group K] [Group.IsFinitelyPresented K] [Group.ResiduallyFinite K],
      NoTorsion K → ∀ δ : Torus →* MulAut K,
      ∃ (B : Type) (_ : Group B) (q : B →* Delta δ) (α : ℕ → B →* MulAut A),
        Groups E q α ∧ Towers q α ∧
        (∀ i, Ordinary.Chains.CyclicTorsion (q.comp (SemidirectProduct.rightHom (φ:=α i)))) ∧
        ∃ w, q w = SemidirectProduct.inr first ∧ (∀ i a, α i w a = a^2) ∧
          ((∀ k, δ first k = k) → (∀ b, Commute w b) ∧
            (∀ b : B ≃* B, (∀ x, q (b x) = q x) → b w = w) ∧ ∀ i, Ordinary.Projected (α i) w)
end Tower

namespace Euler
open ProfiniteFibres.Dilation
def DSpecial (E : ℕ → ℕ → Prop) :=
  ∃ (K : Type) (_ : Group K) (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A)
    (j : RankFour →* A) (B : Type) (_ : Group B)
    (q : B →* Delta (1 : Torus →* MulAut K)) (α : ℕ → B →* MulAut A),
    Localized j ∧ Groups E q α ∧ Tower.Towers q α ∧
    (∀ i, Ordinary.Chains.CyclicTorsion (q.comp (SemidirectProduct.rightHom (φ:=α i)))) ∧
    (∃ w, (∀ b, Commute w b) ∧ (∀ b : B ≃* B, (∀ x, q (b x) = q x) → b w = w) ∧
      ∀ i, (∀ a, α i w a = a^2) ∧ Ordinary.Projected (α i) w) ∧
    ∀ i (U : Subgroup (Ext (α i))) [U.FiniteIndex], Positive U
end Euler

/-- Section 5. The comparison for abelian kernels preserves the real
simplicial seminorm, measured on finite bar chains modulo all boundaries. -/
theorem abelian_seminorm {G D : Type} [Group G] [Group D] (p : G →* D)
    (hp : Function.Surjective p) (hc : ∀ x y : p.ker, x*y = y*x) :
    Ordinary.Chains.Isometry p := by
  sorry

/-- Scalar descent for a central doubling direction, on all finite
covers over the rationals and on those retaining the direction integrally. -/
theorem scalar_homology {A B : Type} [CommGroup A] [Group B] [IsMulTorsionFree A]
    {j : RankFour →* A} {α : B →* MulAut A} {w : B} (h : Dilation.Localized j)
    (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) : Ordinary.Projected α w := by
  sorry

/-- The projections here have target the projected base of the cover,
including the auxiliary free factors. The middle quotient is common
to the family and the doubling direction is fixed. -/
theorem projected_families : ∃ E, Machine.Universal E ∧ Machine.WordModel E ∧
    Surface.Both E ∧ Tower.ProjectedFamilies E ∧ Euler.DSpecial E := by
  sorry

namespace Ordinary
def Stable {G D E : Type} [Group G] [Group D] [Group E] (p : G →* D)
    (u : E →* D) (M : Type) [AddCommGroup M] :=
  ∀ n : ℕ, (∀ f : Raw G M, Cycle n f →
      ∃ b : Raw D M, Cycle n b ∧ Exact n (f - pre p b)) ∧
    (∀ g : Raw D M, Cycle n g → (Exact n (pre p g) ↔ Exact n (pre u g)))

namespace Chains
def StableChains {G D E : Type} [Group G] [Group D] [Group E] (p : G →* D)
    (u : E →* D) (R : Type) [CommRing R] :=
  ∀ n : ℕ, (∀ z : C G R, Closed n z → (∃ y, bd R (n+1) y = push R p z) →
      ∃ y, bd R (n+1) y = z) ∧
    (∀ z : C E R, Closed n z → ∃ w y, Closed n w ∧
      bd R (n+1) y = push R u z - push R p w)
end Chains
open Chains
def Comparison {G D E : Type} [Group G] [Group D] [Group E]
    (p : G →* D) (u : E →* D) (V : Subgroup D) :=
  RealComparison (over p V) ∧ StableChains (over p V) (over u V) ℤ ∧
    ∀ (M : Type) [AddCommGroup M], Stable (over p V) (over u V) M

open CategoryTheory ProfiniteFibres.Dilation
def IntegralDiagram {G H I : Type} [Group G] [Group H] (e : Hat G ≅ Hat H)
    (L : I → Subgroup H) :=
  ∃ (D E : Type) (_ : Group D) (_ : Group E) (p : G →* D) (p' : H →* D)
    (s : G →* E) (s' : H →* E) (u : E →* D) (V : I → Subgroup D) (b : G ≃ H),
    Function.Surjective s ∧ Function.Surjective s' ∧ Function.Surjective u ∧
    (∀ x, u (s x) = p x) ∧ (∀ y, u (s' y) = p' y) ∧
    (∀ x, s x = s' (b x)) ∧ Bounded.IsometricComparison p ∧ Bounded.IsometricComparison p' ∧
    Bounded.Relative p ∧ Bounded.Relative p' ∧
    ∀ i, (V i).FiniteIndex ∧ ((V i).comap p).FiniteIndex ∧ L i = (V i).comap p' ∧
      (∀ x, Matched e (L i) x ↔ x ∈ (V i).comap p) ∧
      Comparison p u (V i) ∧ Comparison p' u (V i) ∧ Bounded.Preserves ((V i).comap p) (L i) b
end Ordinary

/-- Sections 8, 12 and 13, for constant coefficients on any finite
diagram. The common arrows p and p' give the same stabilized images
in integral homology and have identical kernels on cohomology. -/
theorem integral_diagrams {A B D I : Type} [CommGroup A] [Group B] [Group D]
    [Finite I] [IsMulTorsionFree A] {α β : B →* MulAut A} {j : RankFour →* A}
    {q : B →* D} {e : Hat (Ext α) ≅ Hat (Ext β)} (h : Dilation.Localized j)
    {w : B} (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) (hb : ∀ a, β w a = a^2)
    (ht : Tower.Approximates q α β e) (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex] :
    Ordinary.IntegralDiagram e L := by
  sorry

namespace Ordinary.Twisted
open CategoryTheory ProfiniteFibres.Dilation
abbrev Act (G M : Type) [Group G] [AddCommGroup M] := G →* AddMonoid.End M

def Reg {G D M : Type} [Group G] [Group D] [AddCommGroup M]
    (p : G →* D) (ρ : Act G M) (n : ℕ) (f : Raw D M) :=
  Pure n f ∧ (∀ a l, pre (p a * ·) f l = ρ a (f l)) ∧ f [] = 0

def Cyc {G D M : Type} [Group G] [Group D] [AddCommGroup M]
    (p : G →* D) (ρ : Act G M) (n : ℕ) (f : Raw D M) :=
  Reg p ρ (n+1) f ∧ dx f = 0

def Bound {G D M : Type} [Group G] [Group D] [AddCommGroup M]
    (p : G →* D) (ρ : Act G M) (n : ℕ) (f : Raw D M) :=
  ∃ g, Reg p ρ n g ∧ dx g = f

def Stable {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
    (p : G →* D) (s : G →* E) (u : E →* D) (ρ : Act G M) :=
  ∀ n : ℕ, (∀ f : Raw G M, Cyc (MonoidHom.id G) ρ n f →
      ∃ b : Raw D M, Cyc p ρ n b ∧ Bound (MonoidHom.id G) ρ n (f - pre p b)) ∧
    (∀ g : Raw D M, Cyc p ρ n g →
      (Bound (MonoidHom.id G) ρ n (pre p g) ↔ Bound s ρ n (pre u g)))
abbrev Chains (G M : Type) [AddCommGroup M] := List G →₀ M

def leftMost {G : Type} [Group G] : List G → G
  | [] => 1
  | x::_ => x

def simplex {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M) (n : ℕ) :
    Raw G (M →+ Chains G M) := fun l =>
  if l.length = n+1 then
    (Finsupp.singleAddHom (Ordinary.Chains.norm l)).comp (ρ (leftMost l)⁻¹)
  else 0

def project {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M) (n : ℕ) :=
  Finsupp.liftAddHom (simplex ρ n)

def bd {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M) :
    ℕ → Chains G M →+ Chains G M
  | 0 => 0
  | n+1 => Finsupp.liftAddHom (dx (simplex ρ n))

def push {G D M : Type} [Group G] [Group D] [AddCommGroup M] (p : G →* D) :
    Chains G M →+ Chains D M := Finsupp.liftAddHom fun l => Finsupp.singleAddHom (l.map p)

def Closed {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M)
    (n : ℕ) (z : Chains G M) := project ρ n z = z ∧ bd ρ n z = 0

def StableChains {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
    (p : G →* D) (u : E →* D) (θ : Act D M) :=
  ∀ n : ℕ, (∀ z : Chains G M, Closed (θ.comp p) n z → Closed θ n (push p z)) ∧
    (∀ y : Chains G M, push p (bd (θ.comp p) (n+1) y) = bd θ (n+1) (push p y)) ∧
    (∀ z : Chains G M, Closed (θ.comp p) n z → (∃ y, bd θ (n+1) y = push p z) →
      ∃ y, bd (θ.comp p) (n+1) y = z) ∧
    (∀ z : Chains E M, Closed (θ.comp u) n z → ∃ w y, Closed (θ.comp p) n w ∧
      bd θ (n+1) y = push u z - push p w)

def Linked {G H D E M : Type} [Group G] [Group H] [Group D] [Group E] [AddCommGroup M]
    (p : G →* D) (p' : H →* D) (s : G →* E) (s' : H →* E) (u : E →* D)
    (W : Subgroup D) (U : Subgroup H) (ρ : Act U M) :=
  ∃ (r : U →* W) (t : U →* W.comap u) (l : W.comap p →* W.comap u) (θ : Act W M),
    (∀ x, (r x).val = p' x.val) ∧ (∀ x, (t x).val = s' x.val) ∧
    (∀ x, (l x).val = s x.val) ∧ Function.Surjective r ∧ Function.Surjective t ∧
    Function.Surjective l ∧ ρ = θ.comp r ∧
    Stable r t (over u W) ρ ∧ Stable (over p W) l (over u W) (θ.comp (over p W)) ∧
    StableChains r (over u W) θ ∧ StableChains (over p W) (over u W) θ

def LocalDiagram {G H I : Type} [Group G] [Group H] (e : Hat G ≅ Hat H)
    (L : I → Subgroup H) {X : I → Type} [∀ i, AddCommGroup (X i)]
    (r : ∀ i, Act (L i) (X i)) :=
  ∃ (D E : Type) (_ : Group D) (_ : Group E) (p : G →* D) (p' : H →* D)
    (s : G →* E) (s' : H →* E) (u : E →* D) (V : I → Subgroup D) (b : G ≃ H),
    Function.Surjective s ∧ Function.Surjective s' ∧ Function.Surjective u ∧
    (∀ x, u (s x) = p x) ∧ (∀ y, u (s' y) = p' y) ∧
    (∀ x, s x = s' (b x)) ∧ Bounded.IsometricComparison p ∧ Bounded.IsometricComparison p' ∧
    Bounded.Relative p ∧ Bounded.Relative p' ∧
    ∀ i, (V i).FiniteIndex ∧ ((V i).comap p).FiniteIndex ∧ L i = (V i).comap p' ∧
      (∀ x, Matched e (L i) x ↔ x ∈ (V i).comap p) ∧
      Comparison p u (V i) ∧ Comparison p' u (V i) ∧ Bounded.Preserves ((V i).comap p) (L i) b ∧
      Linked p p' s s' u (V i) (L i) (r i)
end Ordinary.Twisted

/-- Sections 9 and 12 on finite diagrams. One simultaneous choice works for
all degrees and any finite list of finitely generated abelian local systems.
The condition on the lift of doubling holds for the projected families. -/
theorem local_diagrams {A B D I : Type} [CommGroup A] [Group B] [Group D]
    [Finite I] [IsMulTorsionFree A] {α β : B →* MulAut A} {j : RankFour →* A}
    {q : B →* D} {e : Hat (Ext α) ≅ Hat (Ext β)} (h : Dilation.Localized j)
    {w : B} (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) (hb : ∀ a, β w a = a^2)
    (fix : ∀ b : B ≃* B, (∀ x, q (b x) = q x) → b w = w)
    (ht : Tower.Approximates q α β e) (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex]
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddGroup.FG (X i)]
    (r : ∀ i, Ordinary.Twisted.Act (L i) (X i)) : Ordinary.Twisted.LocalDiagram e L r := by
  sorry

namespace Tower
def OneEnd (G : Type) [Group G] :=
  ∀ s : G → Prop, (∀ a, {g | ¬ (s g ↔ s (g*a))}.Finite) →
    ∃ c : Prop, {g | ¬ (s g ↔ c)}.Finite
end Tower

/-- End space in terms of finite-boundary cuts. This applies to every
finite-index subgroup in the free, surface and dilated families. -/
theorem one_ended_covers {A B : Type} [CommGroup A] [Group B] [IsMulTorsionFree A]
    {α : B →* MulAut A} (j : RankFour →* A) (hj : Function.Injective j)
    (U : Subgroup (Ext α)) [U.FiniteIndex] : Tower.OneEnd U := by
  sorry

/-- Section 15. Every nontrivial kernel in a residually finite group
produces a finite cover where integral first homology detects it. -/
theorem homology_obstruction {G D : Type} [Group G] [Group D] [Group.ResiduallyFinite G]
    (p : G →* D) (x : G) (hx : x ≠ 1) (hk : p x = 1) :
    ∃ U : Subgroup G, U.FiniteIndex ∧ ∃ z : Ordinary.Chains.C U ℤ, Ordinary.Chains.Closed 1 z ∧
      Ordinary.Chains.push ℤ (p.comp U.subtype) z = 0 ∧ ¬ ∃ y, Ordinary.Chains.bd ℤ 2 y = z := by
  sorry

namespace Ordinary.Twisted
def Pairing {G M N P : Type} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : Act G M) (σ : Act G N) (τ : Act G P) (b : M →+ N →+ P) :=
  ∀ a x y, b (ρ a x) (σ a y) = τ a (b x y)

def cup {G M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (b : M →+ N →+ P) (k : ℕ) (f : Raw G M) (g : Raw G N) : Raw G P :=
  fun l => b (f (l.take (k+1))) (g (l.drop k))

def Products {G D M N P : Type} [Group G] [Group D]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] (p : G →* D)
    (ρ : Act D M) (σ : Act D N) (τ : Act D P) (b : M →+ N →+ P) :=
  (Pairing (ρ.comp p) (σ.comp p) (τ.comp p) b ↔ Pairing ρ σ τ b) ∧
  ∀ k n (f : Raw D M) (g : Raw D N),
    pre p (cup b k f g) = cup b k (pre p f) (pre p g) ∧
    (Pairing ρ σ τ b → Cyc (MonoidHom.id D) ρ k f → Cyc (MonoidHom.id D) σ n g →
      Cyc (MonoidHom.id D) τ (k+n) (cup b k f g) ∧
      (Bound (MonoidHom.id D) ρ k f ∨ Bound (MonoidHom.id D) σ n g →
        Bound (MonoidHom.id D) τ (k+n) (cup b k f g)))
end Ordinary.Twisted

/-- Equivariant coefficient pairings are detected by the common quotient.
The Alexander–Whitney product descends to classes and commutes with inflation. -/
theorem local_products {G D M N P : Type} [Group G] [Group D]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] (p : G →* D) (hp : Function.Surjective p)
    (ρ : Ordinary.Twisted.Act D M) (σ : Ordinary.Twisted.Act D N)
    (τ : Ordinary.Twisted.Act D P) (b : M →+ N →+ P) :
    Ordinary.Twisted.Products p ρ σ τ b := by
  sorry
end ProfiniteFibres
