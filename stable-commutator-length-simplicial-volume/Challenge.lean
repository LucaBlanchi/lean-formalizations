module
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Monoid Function
universe u

section
abbrev Chain (G : Type*) := G →₀ ℝ
abbrev Dual (G : Type*) := Chain G →ₗ[ℝ] ℝ
variable {G H : Type*} [Group G] [Group H]

def atom (x : G) : Chain G := Finsupp.single x 1

def push (i : G →* H) : Chain G →ₗ[ℝ] Chain H := Finsupp.lmapDomain ℝ ℝ i

/-- Homogeneous quasimorphisms of defect at most d, as functionals on finite chains. -/
structure QM (d : ℝ) (q : Dual G) : Prop where
  power : ∀ (x : G) (n : ℤ), q (atom (x ^ n)) = n * q (atom x)
  conj : ∀ (g x : G), q (atom (g*x*g⁻¹)) = q (atom x)
  defect : ∀ (x y : G), |q (atom x) + q (atom y) - q (atom (x*y))| ≤ d

def Cost (d : ℝ) (x : Chain G) (b : ℝ) := ∀ f : Dual G, QM d f → |f x| ≤ b

/-- The extension property on real chains, with no change in defect. -/
def Preserves (i : G →* H) :=
  ∀ d : ℝ, 0 ≤ d → ∀ q : Dual G, QM d q → ∃ p : Dual H, QM d p ∧ p.comp (push i) = q

end
section
variable {G H B K : Type*} [Group G] [Group H] [Group B] [Group K]

/-- Adjustment formula in the direction needed for a two-vertex amalgam.
The boundary costs use the dual normalization (twice scl at defect one). -/
def Adjustment (l : B →* G) (r : B →* H) (i : G →* K) (j : H →* K) :=
  ∀ (x : Chain G) (y : Chain H) (b : ℝ),
    Cost 1 (push i x + push j y) b → ∀ ε : ℝ, 0 < ε →
    ∃ (z : Chain B) (a c : ℝ), Cost 1 (x + push l z) a ∧
      Cost 1 (y - push r z) c ∧ a + c ≤ b + ε

end
section
variable {G H : Type*} [Group G] [Group H] {B K : Type*} [Group B] [Group K]

def Gluing (l : B →* G) (r : B →* H) (i : G →* K) (j : H →* K) :=
  ∀ d : ℝ, 0 ≤ d → ∀ (p : Dual G) (q : Dual H), QM d p → QM d q →
    p.comp (push l) = q.comp (push r) →
    ∃ u : Dual K, QM d u ∧ u.comp (push i) = p ∧ u.comp (push j) = q

end
section
variable (G H : Type u) [Group G] [Group H]

def family : Bool → Type u
  | false => G
  | true => H

instance familyGroup (i : Bool) : Group (family G H i) := by
  cases i
  · exact (inferInstance : Group G)
  · exact (inferInstance : Group H)

variable {G H} {B : Type u} [Group B] (l : B →* G) (r : B →* H)

def legs : (b : Bool) → B →* family G H b
  | false => l
  | true => r

abbrev Amalgam := PushoutI (legs l r)

def first : G →* Amalgam l r := PushoutI.of (φ := legs l r) false
def second : H →* Amalgam l r := PushoutI.of (φ := legs l r) true

def CH := Adjustment l r (first l r) (second l r)

variable {D : Type u} [Group D]
def unitMap : PUnit.{u+1} →* D := 1

abbrev DoubleFree (D : Type u) [Group D] := Amalgam (unitMap (D := D)) unitMap (H := D)

end
section
variable {L B : Type*} [Group L] [Group B]

structure Central (L B : Type*) [Group L] [Group B] where
  π : L →* B
  onto : Surjective π
  central : π.ker ≤ Subgroup.center L

namespace Central
variable (C : Central L B)

def diagonal : Subgroup (L × L) where
  carrier := {u | u.1 = u.2 ∧ C.π u.1 = 1}
  one_mem' := ⟨rfl,map_one _⟩
  mul_mem' := by
    rintro ⟨x,y⟩ ⟨z,w⟩ ⟨h,h'⟩ ⟨g,g'⟩
    exact ⟨congrArg₂ (· * ·) h g, (map_mul C.π x z).trans (by
      change C.π x = 1 at h'
      change C.π z = 1 at g'
      rw [h',g',one_mul])⟩
  inv_mem' := by
    rintro ⟨x,y⟩ ⟨h,h'⟩
    exact ⟨congrArg Inv.inv h, (map_inv C.π x).trans (by
      change C.π x = 1 at h'
      rw [h',inv_one])⟩

instance : C.diagonal.Normal := by
  apply Subgroup.normal_of_le_center
  rintro ⟨x,y⟩ ⟨h,hx⟩
  change x = y at h
  subst y
  have he := Subgroup.mem_center_iff.mp (C.central (show x ∈ C.π.ker from hx))
  exact Subgroup.mem_center_iff.mpr (fun z => Prod.ext (he _) (he _))

abbrev Vertex := (L × L) ⧸ C.diagonal

def pair : L × L →* C.Vertex := QuotientGroup.mk' C.diagonal

def both : L →* C.Vertex :=
  C.pair.comp ((MonoidHom.id L).prod (MonoidHom.id L))

theorem both_ker : C.π.ker ≤ C.both.ker := by
  intro x h
  change C.pair (x,x) = 1
  exact (QuotientGroup.eq_one_iff (N := C.diagonal) (x,x)).mpr ⟨rfl,h⟩

def edge : B →* C.Vertex :=
  C.π.liftOfSurjective C.onto ⟨C.both,C.both_ker⟩

end Central
end
section
variable {F B K : Type*} [Group F] [Group B] [Group K]
variable (p : F →* B)

abbrev relations := ⁅(⊤ : Subgroup F), p.ker⁆

abbrev Cover := F ⧸ relations p

def proj : F →* Cover p := QuotientGroup.mk' _

theorem proj_onto : Surjective (proj p) := QuotientGroup.mk'_surjective _

def descend : Cover p →* B :=
  QuotientGroup.lift _ p (Subgroup.commutator_le_right _ _)

def cover (hp : Surjective p) : Central (Cover p) B where
  π := descend p
  onto b := by
    obtain ⟨x,rfl⟩ := hp b
    exact ⟨proj p x,rfl⟩
  central := by
    intro x hx
    obtain ⟨a,rfl⟩ := proj_onto p x
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨b,rfl⟩ := proj_onto p y
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff (N := relations p) _).mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (show a ∈ p.ker from hx))

end
section
variable {F B J K : Type u} [Group F] [Group B] [Group J] [Group K]
variable (p : F →* B) (hp : Surjective p) (j : B →* J)

abbrev Presented := Amalgam j (cover p hp).edge

end
def Lifts (E : Type u) [Group E] := ∀ {L B : Type u} [Group L] [Group B]
    (C : Central L B) (f : E →* B), ∃ g : E →* L, C.π.comp g = f

section
variable {G H B : Type u} [Group G] [Group H] [Group B]
/-- Glue two homogeneous quasimorphisms using the dual adjustment inequality. -/
theorem glue {l : B →* G} {r : B →* H}
    (h : CH l r) : Gluing l r (first l r) (second l r) := by
  sorry

/-- Exact defect bound for arbitrary injective edge maps. -/
theorem glue_injective {l : B →* G} {r : B →* H}
    (hl : Injective l) (hr : Injective r) : Gluing l r (first l r) (second l r) := by
  sorry

/-- Extension without increasing defect preserves every dual bound. -/
theorem cost_preserved {i : G →* H} (hi : Preserves i)
    {d : ℝ} (hd : 0 ≤ d) (x : Chain G) (b : ℝ) :
    Cost d (push i x) b ↔ Cost d x b := by
  sorry

end
section
variable {L D E J : Type u} [Group L] [Group D] [Group E] [Group J]
variable (i : E →* D) (j : DoubleFree D →* J) (C : Central L (DoubleFree D))

/-- Diagonal embedding into the pushout along a central quotient. -/
theorem diagonal (hi : Injective i) (hi' : Preserves i)
    (hj : Injective j) (lift : Lifts E) :
    ∃ k : E →* Amalgam j C.edge, Injective k ∧ Preserves k := by
  sorry

end
section
variable {E D J : Type u} [Group E] [Group D] [Group J]
/-- Pass from finite normal generation to finite generation. -/
theorem first_stage (i : E →* D) (j : DoubleFree D →* J)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E)
    (normal : (⊤ : Subgroup D).IsFinitelyNormallyGenerated) [Group.FG J] :
    ∃ (K : Type u) (_ : Group K), Group.FG K ∧ ∃ k : E →* K, Injective k ∧ Preserves k := by
  sorry

/-- Finite presentation and simultaneous preservation at the second stage. -/
theorem second_stage {F : Type u} [Group F] [Group.IsFinitelyPresented F]
    [Group.IsFinitelyPresented J] {S : Set F} (gen : Subgroup.closure S = ⊤) (hs : S.Finite)
    (i : E →* D) (j : DoubleFree D →* J) (p : F →* DoubleFree D) (hp : Surjective p)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E) :
    Group.IsFinitelyPresented (Presented p hp j) ∧
      ∃ k : E →* Presented p hp j, Injective k ∧ Preserves k := by
  sorry

end
namespace Lattice
open Set Filter Topology
abbrev V := Fin 4 → ℝ
abbrev Z := (Fin 4 → ℤ) × ℤ
abbrev W := V × ℝ

def point (z : Z) : W := (fun i => (z.1 i : ℝ), z.2)

def proj (a : V) : W →ₗ[ℝ] V where
  toFun x := x.1 + x.2 • a
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add,mul_smul]

def dot (u v : V) := ∑ i, u i * v i

def ball : Set V := {z | dot z z ≤ 1}

def height (K : Set V) (w : V) := sSup ((fun z => |dot w z|) '' K)

/-- A fixed list of test strips. For each e the e-th row uses only v(e). -/
structure Table where
  I : Type
  row : I → ℕ
  z : I → Z
  low : I → ℝ
  high : I → ℝ
  finite : ∀ n, {i | row i ≤ n}.Finite

def Table.truncate (T : Table) (a : V) (v : ℕ → ℝ) (n : ℕ) : Set V :=
  ball ∩ ⋂ i : T.I, ⋂ (_ : T.row i ≤ n),
    {x | |dot (proj a (point (T.z i))) x| ≤ max (T.low i) (min (T.high i) (v (T.row i)))}

def Table.Realizes (T : Table) (a : V) (R : ℕ → ℝ) (N : (ℕ → ℝ) → Seminorm ℝ W) :=
  (∀ t x, N t x = 0 ↔ ∃ c : ℝ, x = c • (-a,(1:ℝ))) ∧
  (∀ e t, R e ≤ t e → t e ≤ 2 * R e → ∃ i, T.row i = e ∧ N t (point (T.z i)) = t e) ∧
  (∀ t t', t ≤ t' → ∀ x, N t x ≤ N t' x) ∧
  ∀ (v : ℕ → ℕ → ℝ) (t : ℕ → ℝ), Antitone v →
    (∀ e, Tendsto (fun n => v n e) atTop (𝓝 (t e))) → ∀ x,
      let f := fun n => height (T.truncate a (v n) n) (proj a x)
      Antitone f ∧ Tendsto f atTop (𝓝 (N t x))

/-- Finite strips and monotone interpolation for any dense lattice projection. -/
theorem any_dense (a : V) (dense : DenseRange (fun z => proj a (point z)))
    (R : ℕ → ℝ) (hR : ∀ i, 0 < R i) :
    ∃ (T : Table) (N : (ℕ → ℝ) → Seminorm ℝ W), T.Realizes a R N := by
  sorry

/-- Existence with one-dimensional kernel. No effectivity assertion. -/
theorem prescribed_values :
    ∃ a : V, ∀ R : ℕ → ℝ, (∀ e, 0 < R e) →
      ∃ (T : Table) (N : (ℕ → ℝ) → Seminorm ℝ W), T.Realizes a R N := by
  sorry

end Lattice

namespace Two
open Function
def Binary (H : Type) [Group H] := ∃ a b : H, Subgroup.closure ({a,b} : Set H) = ⊤

/-- Every countable perfect group embeds in a two-generator group preserving all homogeneous quasimorphisms without defect increase. -/
theorem two_generators (G : Type) [Group G] [Countable G] [Group.IsPerfect G] :
    ∃ (H : Type) (_ : Group H), Binary H ∧
      ∃ ι : G →* H, Injective ι ∧ Preserves ι := by
  sorry

end Two

namespace Rot
open Two
open scoped commutatorElement

abbrev U := CircleDeg1Liftˣ

def act (f : U) (x : ℝ) := f.val x

def tr (x : ℝ) : U := CircleDeg1Lift.translate (Multiplicative.ofAdd x)

variable {X : Type}
def Limited (f : X → U) := ∃ M : ℕ, ∀ x, |act (f x) 0| ≤ M

/-- Every countable family of uniformly displacement-bounded tuples of circle lifts lies in a finitely generated subgroup of the product. -/
theorem finite_encoding (X : Type) (S : Set (X → U)) (hc : S.Countable)
    (h : ∀ f ∈ S, Limited f) :
    ∃ H : Subgroup (X → U), H.FG ∧ S ⊆ H := by
  sorry

variable {G : Type} [Group G]
def Cost : ℕ → G → Prop
  | 0, f => f = 1
  | n+1, f => ∃ a b g : G, ⁅a,b⁆ * g = f ∧ Cost n g

def sclSet (f : G) : Set ℝ := {r | ∃ n k : ℕ, 0 < n ∧ Cost k (f^n) ∧ r=k/(n:ℝ)}

def scl (f : G) : ℝ := sInf (sclSet f)

abbrev Grid (I J : Type) := Multiplicative (I →₀ J →₀ ℤ)

def scalar {J : Type} : (J →₀ ℤ) →+ (J →₀ ℝ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)

/-- The stable commutator length of a translation in the full group of lifts. -/
theorem translation_scl (t : ℝ) : scl (tr t) = |t|/2 := by
  sorry

attribute [local instance 2000] NonUnitalNonAssocSemiring.toDistribSMul

/-- Simultaneously prescribe any countable family of seminorms on free abelian blocks in one two-generator group. No effectiveness or finite presentation requirement. -/
theorem prescribe (I J : Type) [Nonempty I] [Countable I] [Countable J]
    (N : I → Seminorm ℝ (J →₀ ℝ)) :
    ∃ (G : Type) (_ : Group G), Binary G ∧ ∃ ι : Grid I J →* G, Injective ι ∧
      (∀ i v, scl (ι (Multiplicative.ofAdd (Finsupp.single i v))) = N i (scalar v)) ∧
      ∀ e : Grid I J, IsGreatest (Set.range fun i => N i (scalar (e.toAdd i))) (scl (ι e)) := by
  sorry

end Rot

/-- Generalized Bavard duality on a finite list, including the unbounded case. -/
theorem bavard {G : Type} [Group G] (w : List G) (r : ℝ) :
    (∀ n k : ℕ, Rot.Cost k (w.map (fun x => x^n)).prod →
      (n : ℝ) * r ≤ 2*k + w.length) ↔
      ∃ q : Dual G, QM 1 q ∧ r ≤ (w.map (fun x => q (atom x))).sum := by
  sorry

/-- Preservation for the infimum of normalized commutator lengths on elements of finite scl. -/
theorem scl_preserved {G H : Type} [Group G] [Group H] (i : G →* H) (hi : Preserves i)
    (g : G) (hg : (Rot.sclSet g).Nonempty) : Rot.scl (i g) = Rot.scl g := by
  sorry


/-- The finite-presentation step through to the superperfect recipient. Only an
ordinary embedding of the intermediate finitely generated group in a finitely
presented group is required. Perfectness plus Lifts encodes superperfectness. -/
theorem promote {E D J : Type} [Group E] [Group D] [Group J]
    [Group.IsPerfect E] [Group.FG D] [Group.IsFinitelyPresented J] (lift : Lifts E)
    (i : E →* D) (hi : Injective i) (hp : Preserves i) (j : D →* J) (hj : Injective j) :
    ∃ (L : Type) (_ : Group L), Group.IsFinitelyPresented L ∧ Group.IsPerfect L ∧
      Lifts L ∧ ∃ k : E →* L, Injective k ∧ Preserves k := by
  sorry

/-- Without assuming the lifting property of the original perfect subgroup,
one can preserve all quasimorphisms of its superperfect central cover. -/
theorem promote_cover {G H : Type} [Group G] [Group H] [Group.FG G] [Group.IsPerfect G]
    [Group.IsFinitelyPresented H] (j : G →* H) (hj : Injective j) :
    ∃ (U : Type) (_ : Group U), Group.FG U ∧ Group.IsPerfect U ∧ Lifts U ∧
      Nonempty (Central U G) ∧ ∃ (V : Type) (_ : Group V), Group.IsFinitelyPresented V ∧
        Group.IsPerfect V ∧ Lifts V ∧ ∃ k : U →* V, Injective k ∧ Preserves k := by
  sorry

end DiagonalAmalgam
