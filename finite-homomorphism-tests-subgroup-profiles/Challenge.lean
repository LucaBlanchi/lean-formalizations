module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.GroupTheory.Frattini
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Tactic.TFAE
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {I G H : Type} [Group G] [Group H]

def Same (x : I → G) (y : I → H) := ∀ w : FreeGroup I,
    FreeGroup.lift x w = 1 ↔ FreeGroup.lift y w = 1

abbrev Gen (I T : Type) [Group T] := {x : I → T // Function.Surjective (FreeGroup.lift x)}
abbrev Copies (T G : Type) [Group T] [Group G] := {P : Subgroup G // Nonempty (T ≃* P)}
abbrev Marked (I T G : Type) [Group T] [Group G] :=
  {x : I → G // Nonempty (T ≃* (FreeGroup.lift x).range)}

def Profiles (n : ℕ) (G H : Type) [Group G] [Group H] :=
  ∀ (T : Type) [Group T] [Finite T], Nonempty (Gen (Fin n) T) →
    Nat.card (Copies T G) = Nat.card (Copies T H)

def Witness (n l : ℕ) :=
  ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
    Fintype.card G = 2^l ∧ Fintype.card H = 2^l ∧ IsEmpty (G ≃* H) ∧
    Profiles n G H ∧ ∃ e : (Fin n → G) ≃ (Fin n → H), ∀ x, Same x (e x)

/-- A bijection on tuples retains every free-group relation, including repeated entries. -/
theorem tuplePair (l : ℕ) (h : 7 ≤ l) : Witness ((l-1)/2) l := by
  sorry

/-- Every smaller profile fails to distinguish some pair of groups of the prescribed order. -/
theorem lower (l k : ℕ) (h : 7 ≤ l) (hk : k < (l+1)/2) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
      Fintype.card G = 2^l ∧ Fintype.card H = 2^l ∧ IsEmpty (G ≃* H) ∧ Profiles k G H := by
  sorry

section
variable {U V : Type} [Group U] [Group V] [Finite U] [Finite V]
/-- The profile at n generators determines every group of order 2ⁿ. -/
theorem upper (n : ℕ) (g : Nat.card U = 2^n) (h : Nat.card V = 2^n)
    (p : Profiles n U V) : Nonempty (U ≃* V) := by
  sorry

end

namespace Tests

def hL (G T : Type) [Group G] [Group T] := Nat.card (T →* G)

def hR (G T : Type) [Group G] [Group T] := Nat.card (G →* T)

def Extension (Q : Type) [Group Q] (m : ℕ) (G : Type) [Group G] :=
  ∃ f : G →* Q, Function.Surjective f ∧ IsMulCommutative f.ker ∧ ∀ x : f.ker, x^m = 1

def Family (Q : Type) [Group Q] (m : ℕ) (h : (G T : Type) → [Group G] → [Group T] → ℕ) :=
  ∃ n : ℕ, ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    Extension Q m G → Extension Q m H →
    (∀ (T : Type) [Group T] [Finite T], Nat.card T ≤ n → h G T = h H T) →
    Nonempty (G ≃* H)

def Mixed (Q : Type) [Group Q] (m : ℕ) :=
  ∃ n : ℕ, ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    Extension Q m G → Extension Q m H →
    (∀ (T : Type) [Group T] [Finite T], Nat.card T ≤ n →
      hL G T = hL H T ∧ hR G T = hR H T) → Nonempty (G ≃* H)

def SylowCondition (Q : Type) [Group Q] (m : ℕ) :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ m → ∀ P : Sylow p Q,
    (p^2 ∣ m → Subsingleton P) ∧ (¬p^2 ∣ m → IsCyclic P)

def Indecomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] :=
  Nontrivial M ∧ ∀ f : M →ₗ[R] M, (∀ x, f (f x) = f x) →
    (∀ x, f x = 0) ∨ ∀ x, f x = x

def FiniteRepType (R : Type) [Ring R] :=
  ∃ (I : Type) (_ : Fintype I) (M : I → Type) (_ : ∀ i, AddCommGroup (M i))
    (_ : ∀ i, Module R (M i)) (_ : ∀ i, Finite (M i)),
    (∀ i, Indecomposable R (M i)) ∧ ∀ N : Type, ∀ [AddCommGroup N] [Module R N] [Finite N],
      Indecomposable R N → ∃ i, Nonempty (N ≃ₗ[R] M i)

def SplitExtension (Q : Type) [Group Q] (m : ℕ) (G : Type) [Group G] :=
  ∃ (f : G →* Q) (s : Q →* G), Function.RightInverse s f ∧
    IsMulCommutative f.ker ∧ ∀ x : f.ker, x^m = 1

def Failures (Q : Type) [Group Q] (m : ℕ) :=
  ∀ n k : ℕ, ∃ (G : Fin (k+1) → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Finite (G i)),
    (∀ i, SplitExtension Q m (G i)) ∧ (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
    (∀ i j, Nat.card (G i) = Nat.card (G j)) ∧
    ∀ i j (T : Type) [Group T] [Finite T], Nat.card T ≤ n →
      hL (G i) T = hL (G j) T ∧ hR (G i) T = hR (G j) T

end Tests

open Tests

/-- Theorem 1. Bounding the orders of the test groups gives a finite list up to isomorphism. -/
theorem finiteTests (Q : Type) [Group Q] [Finite Q] (m : ℕ) (hm : 1 ≤ m) :
    List.TFAE [Family Q m hL, Family Q m hR, Mixed Q m, SylowCondition Q m,
      FiniteRepType (MonoidAlgebra (ZMod m) Q)] := by
  sorry

/-- The negative cases of Theorem 1 give arbitrarily many split extensions of the same order. -/
theorem counterexamples (Q : Type) [Group Q] [Finite Q] (m : ℕ) (hm : 1 ≤ m)
    (h : ¬ SylowCondition Q m) : Failures Q m := by
  sorry

namespace Siblings

def weight (p n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (p : ℤ)^(n/d)

abbrev ProperSub (X : Type) [Group X] := {H : Subgroup X // H ≠ ⊤}

def Conjugate {X : Type} [Group X] (H J : Subgroup X) :=
  ∃ g : X, ∀ y, y ∈ J ↔ ∃ x ∈ H, g*x*g⁻¹ = y

def SubMatching (X Y : Type) [Group X] [Group Y] :=
  ∃ e : ProperSub X ≃ ProperSub Y,
    (∀ H, Nonempty (H.val ≃* (e H).val)) ∧
    (∀ H J, Conjugate H.val J.val ↔ Conjugate (e H).val (e J).val) ∧
    (∀ H, H.val = frattini X ↔ (e H).val = frattini Y) ∧
    (∀ H n, H.val = Subgroup.upperCentralSeries X n ↔
      (e H).val = Subgroup.upperCentralSeries Y n) ∧
    ∀ H n, H.val = (⊤ : Subgroup X).lowerCentralSeries n ↔
      (e H).val = (⊤ : Subgroup Y).lowerCentralSeries n

abbrev Kernel (X : Type) [Group X] := {N : Subgroup X // N.Normal ∧ N ≠ ⊥}

def QuotMatching (X Y : Type) [Group X] [Group Y] :=
  ∃ e : Kernel X ≃ Kernel Y, ∀ N : Kernel X,
    let _hN : N.val.Normal := N.property.1
    let _hM : (e N).val.Normal := (e N).property.1
    Nonempty (X ⧸ N.val ≃* Y ⧸ (e N).val)

def SiblingTuple (p n : ℕ) :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (X : I → Type)
    (_ : ∀ i, Group (X i)) (_ : ∀ i, Finite (X i)) (_ : ∀ i, Group.IsNilpotent (X i)),
    weight p n ≤ ((Nat.card I * (n * (p-1)) : ℕ) : ℤ) ∧
    (∀ i, Nat.card (X i) = p^(2*n+1) ∧ Group.nilpotencyClass (X i) = 2 ∧
      Monoid.exponent (X i) = p^2 ∧ ∃ V : Subgroup (X i), V.index = p ∧ IsMulCommutative V) ∧
    (∀ i j, i ≠ j → IsEmpty (X i ≃* X j)) ∧
    ∀ i j, SubMatching (X i) (X j) ∧ QuotMatching (X i) (X j) ∧
      ∀ (T : Type) [Group T] [Finite T], ¬p^(2*n+1) ∣ Nat.card T →
        hL (X i) T = hL (X j) T ∧ hR (X i) T = hR (X j) T

end Siblings

/-- Theorem 2. Multiply through by n(p−1) in the size inequality. -/
theorem siblings (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) : Siblings.SiblingTuple p n := by
  sorry

namespace Characters
variable {X : Type} [Group X]

def Row (χ : X → ℂ) :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ X V), Representation.IsIrreducible ρ ∧ χ = ρ.character

def PowerTables (X Y : Type) [Group X] [Group Y] :=
  ∃ f : X → Y, (∀ x y, IsConj (f x) (f y) ↔ IsConj x y) ∧
    (∀ y, ∃ x, IsConj (f x) y) ∧ (∀ x (n : ℕ), IsConj (f (x^n)) ((f x)^n)) ∧
    (∀ χ : Y → ℂ, Row χ → Row (χ ∘ f)) ∧
    (∀ ψ : X → ℂ, Row ψ → ∃ χ : Y → ℂ, Row χ ∧ ψ = χ ∘ f)

end Characters

namespace Siblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] {n : ℕ}

def Model (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (a : K) (X : Type) [Group X] :=
  ∃ q : ((Fin n → ZMod (p^2)) × ZMod p) ≃ X,
    ∀ x y : Fin n → ZMod (p^2), ∀ s t : ZMod p,
      let w := e (fun i => ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (y i))
      let u := e.symm (s • (a*w))
      q (x,s) * q (y,t) = q (x+y+(fun i => (p : ZMod (p^2)) * (u i).val),s+t)

end Siblings

open Siblings Characters

/-- Proposition 8 for every nonzero multiplier in the cyclic action. -/
theorem powerMaps {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Finite K] {a b : K} {X Y : Type} [Group X] [Group Y] (hn : 2 ≤ n)
    (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : Model e a X) (hy : Model e b Y) (h : PowerTables X Y) : Nonempty (X ≃* Y) := by
  sorry

namespace Siblings

abbrev Degree (p n : ℕ) (K : Type) [Fact p.Prime] [Field K] [Algebra (ZMod p) K] :=
  {x : K // (minpoly (ZMod p) x).natDegree = n}

end Siblings

namespace Planes
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

abbrev D (p : ℕ) := Multiplicative (ZMod p × ZMod p)

def lin (a : K) (d : D p) := d.toAdd.1 • (1 : K) + d.toAdd.2 • a

namespace Cut

def Minimum (h : (X T : Type) → [Group X] → [Group T] → ℕ)
    (X Y : Type) [Group X] [Group Y] (m : ℕ) :=
  (∀ (T : Type) [Group T] [Finite T], Nat.card T < m → h X T = h Y T) ∧
  ∃ (T : Type) (_ : Group T) (_ : Finite T), Nat.card T = m ∧ h X T ≠ h Y T

end Cut

def PlaneModel (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [Algebra (ZMod p) E]
    (a : E) (X : Type) [Group X] :=
  ∃ q : ((E × E) × D p) ≃ X,
    ∀ x y v w : E, ∀ d e : D p,
      q ((x,v),d) * q ((y,w),e) = q ((x+y,v+w+lin a d*y),d*e)

def SharpPair (n : ℕ) :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : Finite E) (a b : E)
    (X Y : Type) (_ : Group X) (_ : Group Y) (_ : Finite X) (_ : Finite Y),
    Module.finrank (ZMod 2) E = n ∧ (minpoly (ZMod 2) a).natDegree = n ∧
    (minpoly (ZMod 2) b).natDegree = n ∧ PlaneModel 2 a X ∧ PlaneModel 2 b Y ∧
    Nat.card X = 2^(2*n+2) ∧ Nat.card Y = 2^(2*n+2) ∧ IsEmpty (X ≃* Y) ∧
    Cut.Minimum hL X Y (2^(2*n-1)) ∧ Cut.Minimum hR X Y (2^(2*n+2))

end Planes

namespace Families
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

abbrev Irr (p n : ℕ) [Fact p.Prime] :=
  {f : Polynomial (ZMod p) // f.Monic ∧ Irreducible f ∧ f.natDegree = n}

def Select (a : Irr p n → Degree p n K) := ∀ f, minpoly (ZMod p) (a f).val = f.val

def Basic {V : Type} [AddCommGroup V] (f : D → V → V) (X : Type) [Group X] :=
  ∃ e : X ≃ V × D, ∀ x y, e (x*y) = ((e x).1 + f (e x).2 (e y).1,(e x).2 * (e y).2)

/-- Equivariant functions on Q and c regular summands, with Q acting by right translation. -/
def Induced {V : Type} [AddCommGroup V] (p c : ℕ) (R : Subgroup Q) (t : R →* D)
    (f : D → V → V) (X : Type) [Group X] :=
  ∃ e : X ≃ (({u : Q → V // ∀ (r : R) (q : Q), u (r.val*q) = f (t r) (u q)} ×
    (Q → Fin c → ZMod p)) × Q), ∀ x y,
    (e (x*y)).2 = (e x).2 * (e y).2 ∧
    ∀ q, (e (x*y)).1.1.val q = (e x).1.1.val q + (e y).1.1.val (q*(e x).2) ∧
      (e (x*y)).1.2 q = (e x).1.2 q + (e y).1.2 (q*(e x).2)

def Agree (p l s : ℕ) (X Y : Type) [Group X] [Group Y] :=
  ∀ (T : Type) [Group T] [Finite T],
    (¬p^l ∣ Nat.card T → hL X T = hL Y T) ∧ (¬p^s ∣ Nat.card T → hR X T = hR Y T)

/-- All degree-n parameters are compared. The class bound holds for every selection of
one root per monic irreducible. The divisibility thresholds are strict valuation bounds. -/
def Quantitative {V : Type} [AddCommGroup V] (p n c l s m : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [Algebra (ZMod p) E] (R : Subgroup Q) (t : R →* D)
    (f : E → D → V → V) :=
  ∃ (H G : Degree p n E → Type) (_ : ∀ i, Group (H i)) (_ : ∀ i, Group (G i))
    (_ : ∀ i, Finite (H i)) (_ : ∀ i, Finite (G i)),
    (∀ i, Basic (f i.val) (H i) ∧ Induced p c R t (f i.val) (G i) ∧
      SplitExtension Q m (G i) ∧ Nat.card (H i) = p^s ∧
      Nat.card (G i) = ((p^(2*n))^R.index * (p^c)^Nat.card Q) * Nat.card Q) ∧
    (∀ i j, Agree p l s (H i) (H j) ∧ Agree p l s (G i) (G j)) ∧
    (∃ a : Irr p n → Degree p n E, Select a) ∧
    weight p n = ((Nat.card (Irr p n) * n : ℕ) : ℤ) ∧
    ∀ a : Irr p n → Degree p n E, Select a →
      ∃ (I : Type) (_ : Finite I) (x : I → Irr p n),
        Nat.card (Irr p n) ≤ Nat.card I * (Nat.card (MulAut Q) * R.index) ∧
        ∀ i j, i ≠ j → IsEmpty (G (a (x i)) ≃* G (a (x j)))

def planeAction (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [Algebra (ZMod p) E]
    (a : E) (d : Planes.D p) (x : E × E) := x + (0,Planes.lin a d*x.1)

def cyclicAction (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (a : K)
    (d : Multiplicative (ZMod p)) (x : Fin n → ZMod (p^2)) :=
  let w := e (fun i => ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x i))
  let u := e.symm (d.toAdd • (a*w))
  x + fun i => (p : ZMod (p^2)) * (u i).val

end Families

open Families

/-- Proposition 7 for equation (2), including the smaller binary left threshold. -/
theorem planeTests {p n c : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Finite K] {Q : Type} [Group Q] [Finite Q] (hn : 2 ≤ n) (h : Module.finrank (ZMod p) K = n)
    (R : Subgroup Q) (t : R →* Planes.D p) (ht : Function.Surjective t) (hc : Nat.card Q < p^c) :
    Quantitative p n c (if p = 2 then 2*n-1 else 2*n+2) (2*n+2) p R t (planeAction p (E := K)) := by
  sorry

/-- Proposition 7 for equation (3), in any choice of field coordinates. -/
theorem cyclicTests {p n c : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Finite K] {Q : Type} [Group Q] [Finite Q] (hn : 2 ≤ n)
    (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (R : Subgroup Q) (t : R →* Multiplicative (ZMod p))
    (ht : Function.Surjective t) (hc : Nat.card Q < p^c) :
    Quantitative p n c (2*n+1) (2*n+1) (p^2) R t (cyclicAction e) := by
  sorry

/-- One binary pair attains both minima in Proposition 7. -/
theorem sharpPair (n : ℕ) (hn : 6 ≤ n) : Planes.SharpPair n := by
  sorry

end TwoProfiles
