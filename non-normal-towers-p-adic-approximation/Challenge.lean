module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public noncomputable section

namespace NonNormalTower

/-- Name this instance uniformly in the independent statement and proof modules. -/
theorem ringIdSurj (R : Type) [CommRing R] : RingHomSurjective (RingHom.id R) := inferInstance

attribute [local instance] ringIdSurj

open Classical Monoid Filter Topology Module

variable {p : ℕ} {Γ B X : Type} [Group Γ] [Group B]

abbrev Motion (B X : Type) [Group B] := B →* Equiv.Perm X

def depth (p : ℕ) := if p = 2 then 4 else 2

def seed (p : ℕ) (b : Bool) :=
  if p = 2 then (if b then 3 else 5) else 1 + p

def degree (p : ℕ) (b : Bool) := 1 + p^depth p * seed p b

def unitPart (p : ℕ) (b : Bool) (k : ℕ) := (degree p b ^ (p^k) - 1) / p^(depth p+k)

def Basic (p : ℕ) (N : Subgroup Γ) := N.Normal ∧ ∃ n : ℕ, N.index = p^n

def Residual (p : ℕ) (Γ : Type) [Group Γ] :=
  ∀ g : Γ, g ≠ 1 → ∃ N : Subgroup Γ, Basic p N ∧ g ∉ N

abbrev Test (p : ℕ) (Γ : Type) [Group Γ] := {N : Subgroup Γ // Basic p N}

instance (N : Test p Γ) : N.val.Normal := N.property.1

def DiscreteQuotient (N : Test p Γ) := Γ ⧸ N.val

instance (N : Test p Γ) : Group (DiscreteQuotient N) :=
  inferInstanceAs (Group (Γ ⧸ N.val))

instance (N : Test p Γ) : TopologicalSpace (DiscreteQuotient N) := ⊥

instance (N : Test p Γ) : DiscreteTopology (DiscreteQuotient N) := ⟨rfl⟩

instance (N : Test p Γ) : IsTopologicalGroup (DiscreteQuotient N) :=
  by infer_instance

def diagonalMap (p : ℕ) (Γ : Type) [Group Γ] : Γ →* ∀ N : Test p Γ, DiscreteQuotient N :=
  MonoidHom.pi fun N => QuotientGroup.mk' N.val

abbrev Completion (p : ℕ) (Γ : Type) [Group Γ] :=
  ↥(diagonalMap p Γ).range.topologicalClosure

def embedding (p : ℕ) (Γ : Type) [Group Γ] : Γ →* Completion p Γ :=
  (diagonalMap p Γ).codRestrict _ (fun g =>
    (diagonalMap p Γ).range.le_topologicalClosure ⟨g,rfl⟩)

abbrev Roles (p : ℕ) := Option {b : Bool // b = false ∨ p = 2}

namespace Mapping

def rels (A : ℕ) : Set (FreeGroup Bool) :=
  {FreeGroup.of true * FreeGroup.of false * (FreeGroup.of false^A * FreeGroup.of true)⁻¹}

abbrev Bg (A : ℕ) := PresentedGroup (rels A)

def x (A : ℕ) : Bg A := PresentedGroup.of false

def t (A : ℕ) : Bg A := PresentedGroup.of true

def differential {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) : ((Y → ℤ) × (Y → ℤ)) →+ (Y → ℤ) where
  toFun c y := c.1 (α (t A)⁻¹ y) + c.2 (α (x A*(t A)⁻¹) y)
    - c.2 (α (t A)⁻¹ y) - ∑ j ∈ Finset.range A, c.1 (α (x A^j) y)
  map_zero' := by ext; simp
  map_add' c d := by
    funext y
    simp only [Prod.fst_add,Prod.snd_add, Pi.add_apply,Finset.sum_add_distrib]
    ring

end Mapping

open Mapping

def magnitude (p : ℕ) : Roles p → ℕ
  | none => 1
  | some b => degree p b.val

abbrev Factors (p : ℕ) (i : Roles p) := Bg (magnitude p i)

abbrev GroupAt (p : ℕ) := CoprodI (Factors p)

def circle (p : ℕ) (i : Roles p) : GroupAt p :=
  CoprodI.of (M := Factors p) (i := i) (x (magnitude p i))

def stepCircle (p : ℕ) (i : Roles p) := circle p i ^ magnitude p i

def cosets (H : Subgroup Γ) : Motion Γ (Γ ⧸ H) := MulAction.toPermHom _ _

def actionAt {ι : Type} {B : ι → Type} [∀ i, Group (B i)] (H : Subgroup (CoprodI B)) (i : ι) : Motion (B i) (CoprodI B ⧸ H) :=
  (cosets H).comp CoprodI.of

def Open {G : Type} [TopologicalSpace G] [Group G] (H : Subgroup G) := IsOpen (H : Set G)

def Descending {G : Type} [TopologicalSpace G] [Group G] (U : ℕ → Subgroup G) :=
  Antitone U ∧ (∀ i, Open (U i)) ∧ ∀ x : G, (∀ i, x ∈ U i) → x = 1

def CompletedTower (p : ℕ) {G : Type} [TopologicalSpace G] [Group G] (N H : ℕ → Subgroup G) :=
  Descending N ∧ Descending H ∧
  ∀ i, (N i).Normal ∧ H i ≤ N i ∧ N (i+1) ≤ H i ∧ (H i).relIndex (N i) = p ∧ ¬(H i).Normal

theorem productTopology (p : ℕ) :
    IsTopologicalGroup ((N : Test p (GroupAt p)) → DiscreteQuotient N) := inferInstance

attribute [local instance] productTopology

abbrev G (p : ℕ) := Completion p (GroupAt p)

def Away (p : ℕ) (M : Type) [AddCommGroup M] :=
  {x : M // ∃ m : ℕ, m.Coprime p ∧ m • x = 0}

/-- All two-cells in the presentation cover split by wedge factor. There
are no three-cells. The group is the product of the integral cokernels. -/
abbrev Htwo (p : ℕ) (H : Subgroup (G p)) :=
  ∀ i : Roles p,
    let K := H.comap (embedding p (GroupAt p))
    ((GroupAt p ⧸ K → ℤ) ⧸ (differential (A := magnitude p i) (actionAt K i)).range)

def b (p : ℕ) (H : Subgroup (G p)) := Module.finrank ℤ (Htwo p H)

def T (p : ℕ) (H : Subgroup (G p)) := Nat.card (Away p (Htwo p H))

def PrincipalUnit [Fact p.Prime] (y : ℤ_[p]) := (p : ℤ_[p]) ∣ y-1

section
variable {U A V : Type} [Group U] [AddCommGroup A] [AddCommGroup V]

/-- The properties of the lower p-series used in Section 2. -/
structure Filtration (p : ℕ) (D : ℕ → Subgroup U) : Prop where
  start : D 0 = ⊤
  shrink : Antitone D
  step : ∀ i g, g ∈ D i → g^p ∈ D (i+1)
  roots : ∀ i j g, g ∈ D (i+j) → ∃ x ∈ D i, x^(p^j) = g
  comm : ∀ i j g h, g ∈ D i → h ∈ D j → (h*g)⁻¹*(g*h) ∈ D (i+j+1)

def fixed {U X : Type} [Group U] (ρ : Motion U X) (H : Subgroup U) : Set X :=
  {z | ∀ h ∈ H, ρ h z = z}

def linFixed {R : Type} [CommRing R] [Module R V] (ρ : U →* Module.End R V) (H : Subgroup U) : Submodule R V where
  carrier := {z | ∀ h ∈ H, ρ h z = z}
  add_mem' := fun hx hy h hh => by rw [map_add, hx h hh,hy h hh]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := fun a _ hz h hh => by rw [map_smul,hz h hh]

structure Deck (Q R A B : Type) [Group Q] [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] where
  src : Q →* Module.End R A
  tgt : Q →* Module.End R B
  δ : A →ₗ[R] B
  equivariant : ∀ g a, δ (src g a) = tgt g (δ a)

end

namespace Deck
variable {Q A B R : Type} [Group Q] [CommRing R] [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B] (C : Deck Q R A B)

def restricted (S : Subgroup Q) : linFixed C.src S →ₗ[R] linFixed C.tgt S :=
  C.δ.restrict fun a ha g hg => by rw [←C.equivariant,ha g hg]

abbrev downstairs (S : Subgroup Q) := linFixed C.tgt S ⧸ LinearMap.range (C.restricted S)

end Deck

def DepthOpen {U : Type} [Group U] (D : ℕ → Subgroup U) (H : Subgroup U) := ∃ i, D i ≤ H

def Approximates {U : Type} [Group U] (p : ℕ) [Fact p.Prime] (D : ℕ → Subgroup U) (b : Subgroup U → ℕ)
    (rate : ℕ → ℕ) :=
  ∃ x : ℤ_[p], (∀ d m, p^m ∣ rate d → ∀ H, DepthOpen D H → H ≤ D d →
    (p:ℤ_[p])^m ∣ (b H : ℤ_[p])-x) ∧
    ∀ H : ℕ → Subgroup U, (∀ i, DepthOpen D (H i)) → (∀ d, ∀ᶠ i in atTop, H i ≤ D d) →
      Tendsto (fun i => (b (H i) : ℤ_[p])) atTop (𝓝 x)

def sizeAt (p ℓ d : ℕ) := orderOf (ℓ : ZMod (p^(d+1)))

def reduceMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ℓ : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod ℓ) := M.map (Int.castRingHom _)

def nullity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) :=
  finrank (ZMod ℓ) (LinearMap.ker ((reduceMatrix M ℓ ^ m).mulVecLin - 1))

def loss (p : ℕ) := if p = 2 then 1 else 0

def firstDepth (p : ℕ) := loss p + 1

def slope (p : ℕ) := 1+p^firstDepth p

abbrev Height (B : Type) [Group B] := B →* Multiplicative ℤ

def ht {B : Type} [Group B] (φ : Height B) (b : B) : ℤ := Multiplicative.toAdd (φ b)

namespace Mapping
open Multiplicative

def stable (A : ℕ) : Height (Bg A) :=
  PresentedGroup.toGroup (f := fun b : Bool => ofAdd (if b then (1:ℤ) else 0)) (by
    rintro r (rfl : r = _)
    simp)

end Mapping

theorem shiftOne (A p n : ℕ) :
    (Equiv.addLeft (ht (stable A) 1 : ZMod (p^n)) : Equiv.Perm _) = 1 := by
  ext y; change _ + y = y; simp [ht]

theorem shiftMul (A p n : ℕ) (g h : Bg A) :
    (Equiv.addLeft (ht (stable A) (g*h) : ZMod (p^n)) : Equiv.Perm _) =
    (Equiv.addLeft (ht (stable A) g : ZMod (p^n)) : Equiv.Perm _) *
    Equiv.addLeft (ht (stable A) h : ZMod (p^n)) := by
    ext y
    change (↑(ht (stable A) (g*h)) : ZMod (p^n)) + y =
      ↑(ht (stable A) g) + (↑(ht (stable A) h) + y)
    rw [show ht (stable A) (g*h) = ht (stable A) g + ht (stable A) h by rw [ht,map_mul];rfl,Int.cast_add,add_assoc]

def shift (A p n : ℕ) : Motion (Bg A) (ZMod (p^n)) where
  toFun g := Equiv.addLeft (ht (stable A) g : ZMod (p^n))
  map_one' := shiftOne A p n
  map_mul' := shiftMul A p n

def torus (p n : ℕ) : Motion (Bg 1) (ZMod (p^n)) := 1

abbrev CellH {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) :=
  (Y → ℤ) ⧸ (differential α).range

section
variable {E I : Type} [Group E] [TopologicalSpace E]

def DenseFG (E : Type) [Group E] [TopologicalSpace E] :=
  ∃ S : Finset E, Dense (Subgroup.closure (S : Set E) : Set E)

def points (H L : Subgroup E) := (fixed (cosets L) H).ncard

def Admissible (L : I → Subgroup E) :=
  (∀ i, Open (L i)) ∧ ∀ H, Open H → {i | (fixed (cosets (L i)) H).Nonempty}.Finite

def TransitiveTest (p : ℕ) (H : ℕ → Subgroup E) :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∀ L, Open L → points (H n) L ≡ L.index [MOD p^m]

def OrbitApprox (p : ℕ) [Fact p.Prime] (H : ℕ → Subgroup E) :=
  ∀ (I : Type) (L : I → Subgroup E), Admissible L → ∃ x : ℤ_[p],
    HasSum (fun i => ((L i).index : ℤ_[p])) x ∧
    Tendsto (fun n => ∑' i, (points (H n) (L i) : ℤ_[p])) atTop (𝓝 x)

structure VirtualBasis (p : ℕ) (N : ℕ → Subgroup E) : Prop where
  tower : Descending N
  normal : ∀ i, (N i).Normal
  pro : ∀ i, letI := normal i
             IsPGroup p ((N 0).map (QuotientGroup.mk' (N i)))

def TestLimit (p : ℕ) [Fact p.Prime] (b : Subgroup E → ℕ) :=
  ∃ x : ℤ_[p], ∀ T : ℕ → Subgroup E, (∀ i, Open (T i)) → TransitiveTest p T →
    Tendsto (fun i => (b (T i) : ℤ_[p])) atTop (𝓝 x)

end

namespace Mapping
variable {A : ℕ} {Y : Type} (R : Type) [CommRing R] (α : Motion (Bg A) Y)

def coB : ((Y → R) × (Y → R)) →ₗ[R] (Y → R) where
  toFun c y := c.1 (α (t A)⁻¹ y) + c.2 (α (x A*(t A)⁻¹) y)
    - c.2 (α (t A)⁻¹ y) - ∑ j ∈ Finset.range A, c.1 (α (x A^j) y)
  map_add' c d := by
    funext y
    simp only [Prod.fst_add,Prod.snd_add, Pi.add_apply,Finset.sum_add_distrib]
    ring
  map_smul' k c := by
    funext y
    simp only [Prod.smul_fst,Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul,Finset.mul_sum,mul_sub,mul_add]

abbrev cellCoeff := (Y → R) ⧸ LinearMap.range (coB R α)

end Mapping

abbrev HtwoR (R : Type) [CommRing R] (p : ℕ) (H : Subgroup (G p)) :=
  ∀ i : Roles p,
    let K := H.comap (embedding p (GroupAt p))
    cellCoeff R (A := magnitude p i) (actionAt K i)

abbrev integerAway (p : ℕ) := Localization (Submonoid.powers (p:ℤ))

def bettiQ (p : ℕ) (H : Subgroup (G p)) := finrank ℚ (HtwoR ℚ p H)

def torsionLocalized (p : ℕ) (H : Subgroup (G p)) :=
  Nat.card (Submodule.torsion (integerAway p) (HtwoR (integerAway p) p H))

def Joint (p : ℕ) [Fact p.Prime] (H : ℕ → Subgroup (G p)) (x y : ℤ_[p]) :=
  Tendsto (fun i => (bettiQ p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
  Tendsto (fun i => (torsionLocalized p (H i) : ℤ_[p])) atTop (𝓝 y)

def cyclicKer {V K : Type} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (m : ℕ) : Submodule K (ZMod m → V) where
  carrier := {x | ∀ i, x (i+1) = T (x i)}
  add_mem' := fun hx hy i => by rw [Pi.add_apply,Pi.add_apply,map_add,hx i,hy i]
  smul_mem' := fun a _ hx i => by rw [Pi.smul_apply,Pi.smul_apply,map_smul,hx i]
  zero_mem' := fun _ => (map_zero T).symm

def bouquetBetti {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) :=
  finrank (ZMod ℓ) (cyclicKer (reduceMatrix M ℓ).mulVecLin m)

def CompactEstimate {E : Type} [Group E] [TopologicalSpace E] (p : ℕ) [Fact p.Prime] (D : ℕ → Subgroup E)
    (b : Subgroup E → ℕ) (rate : ℕ → ℕ) :=
  ∃ x : ℤ_[p], (∀ d m, p^m ∣ rate d → ∀ H, Open H → H ≤ D d →
    (p:ℤ_[p])^m ∣ (b H : ℤ_[p])-x) ∧
    ∀ H : ℕ → Subgroup E, Descending H → Tendsto (fun i => (b (H i) : ℤ_[p])) atTop (𝓝 x)

namespace Cells
variable {E X I J K : Type} [Group E] (R : Type) [CommRing R]

abbrev Rows (E I J : Type) := J → List (I × E × ℤ)

def sumRow (α : Motion E X) (D : List (I × E × ℤ)) (x : X) (v : X → I → R) :=
  (D.map fun (i,g,z) => z • v (α g x) i).sum

def cob (α : Motion E X) (D : Rows E I J) : (X → I → R) →ₗ[R] (X → J → R) where
  toFun v x j := sumRow R α (D j) x v
  map_add' v w := by
    funext x j
    simp only [Pi.add_apply]
    unfold sumRow
    induction D j with
    | nil => simp
    | cons a t ih => rcases a with ⟨i,g,z⟩; simp [add_add_add_comm]
  map_smul' k v := by
    funext x j
    simp only [Pi.smul_apply,RingHom.id_apply]
    unfold sumRow
    induction D j with
    | nil => simp
    | cons a t ih =>
      rcases a with ⟨i,g,z⟩
      simp only [List.map_cons,List.sum_cons,Pi.smul_apply,smul_add,smul_comm z k] at ih ⊢
      rw [ih]

def regular (E : Type) [Group E] : Motion E E := MulAction.toPermHom E E

def restrictRows (H : Subgroup E) (I : Type) : ((E ⧸ H) → I → R) →ₗ[R] (E → I → R) where
  toFun x g := x ↑g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_inj (H : Subgroup E) (I : Type) : Function.Injective (restrictRows R H I) := by
  intro v w e
  funext y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  exact congrFun e g

lemma restrict_cob (H : Subgroup E) (D : Rows E I J) (x : (E ⧸ H) → I → R) :
    restrictRows R H J (cob R (cosets H) D x) = cob R (regular E) D (restrictRows R H I x) := rfl

structure Window (E R I J K : Type) [Group E] [CommRing R] where
  lower : Rows E I J
  upper : Rows E J K
  chain : ∀ x, cob R (regular E) upper (cob R (regular E) lower x) = 0

namespace Window

variable {E R I J K : Type} [Group E] [CommRing R] (W : Window E R I J K)
  (H : Subgroup E)

lemma chain_cover (x : E ⧸ H → I → R) :
    cob R (cosets H) W.upper (cob R (cosets H) W.lower x) = 0 := by
  apply restrict_inj R H K
  rw [restrict_cob,restrict_cob,W.chain,map_zero]

def boundary :=
  (cob R (cosets H) W.lower).codRestrict (LinearMap.ker (cob R (cosets H) W.upper))
    (W.chain_cover H)

abbrev cohomology := LinearMap.ker (cob R (cosets H) W.upper) ⧸
  LinearMap.range (W.boundary H)

end Window
end Cells

def Virtual (p : ℕ) (E : Type) [Group E] [TopologicalSpace E] :=
  (∀ g : E, g ≠ 1 → ∃ L : Subgroup E, Open L ∧ L.Normal ∧ g ∉ L) ∧
  ∃ P : Subgroup E, Open P ∧ ∀ L : Subgroup E, Open L → ∀ _ : L.Normal,
    IsPGroup p (P.map (QuotientGroup.mk' L))

def Converges {E : Type} [Group E] [TopologicalSpace E] (p : ℕ) [Fact p.Prime] (H : ℕ → Subgroup E) :=
  ∀ (I : Type) (L : I → Subgroup E), Admissible L →
    Tendsto (fun n => ∑' i, (points (H n) (L i) : ℤ_[p])) atTop
      (𝓝 (∑' i, ((L i).index : ℤ_[p])))

def reduction (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Multiplicative ℤ_[p] →* Multiplicative (ZMod (p^n)) :=
  AddMonoidHom.toMultiplicative (PadicInt.toZModPow n).toAddMonoidHom

def cyclicLevels (p : ℕ) [Fact p.Prime] (n : ℕ) := (reduction p n).ker

def gradient {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) (v : Y → ℤ) :=
  (fun y => v (α (x A) y) - v y, fun y => v (α (t A) y) - v y)

def universalSheet (p : ℕ) (i : Roles p) : Motion (Bg (magnitude p i)) (GroupAt p) :=
  (Cells.regular (GroupAt p)).comp (CoprodI.of (M:=Factors p) (i:=i))

/-- §4. Residual p and the faithful map into the full pro-p completion. -/
theorem residual_p (p : ℕ) [Fact p.Prime] :
    Residual p (GroupAt p) ∧ Function.Injective (embedding p (GroupAt p)) := by
  sorry

/-- §4. Even the vertical edge component detects every finite 2-cycle upstairs. -/
theorem vertical_injective (p : ℕ) [Fact p.Prime]
    (c : ∀ _i : Roles p, GroupAt p → ℤ)
    (hs : ∀ i, (Function.support (c i)).Finite)
    (hc : ∀ i g, c i (stepCircle p i*g) - c i g = 0) : c = 0 := by
  sorry

/-- Theorem 2, normal limits in the integral cellular model. -/
theorem normal_limits (p : ℕ) [Fact p.Prime] (N : ℕ → Subgroup (G p))
    (h : Descending N) (hn : ∀ i, (N i).Normal) :
    Tendsto (fun i => (b p (N i) : ℤ_[p])) atTop (𝓝 0) ∧
    Tendsto (fun i => (T p (N i) : ℤ_[p])) atTop (𝓝 1) := by
  sorry

/-- §4. Arbitrary varying targets at precision p^(i+1). -/
theorem varying_targets (p : ℕ) [Fact p.Prime] (x y : ℕ → ℤ_[p])
    (hy : ∀ i, PrincipalUnit (y i)) :
    ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧ ∀ i,
      PadicInt.toZModPow (i+1) (b p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (x i) ∧
      PadicInt.toZModPow (i+1) (T p (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (y i) := by
  sorry

/-- Theorem 2. Full simultaneous limit spectrum on descending open towers,
with cyclic refinements of cofinal normal subgroups attaining all pairs. -/
theorem simultaneous_prescription (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    ((∃ H : ℕ → Subgroup (G p), Descending H ∧
      Tendsto (fun i => (b p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (T p (H i) : ℤ_[p])) atTop (𝓝 y)) ↔ PrincipalUnit y) ∧
    (PrincipalUnit y → ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧
      Tendsto (fun i => (b p (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (T p (H i) : ℤ_[p])) atTop (𝓝 y)) := by
  sorry

/-- Section 2, the finite-set congruence. -/
theorem finite_set_bound {U X : Type} [Group U] {p d : ℕ} {D : ℕ → Subgroup U} {H : Subgroup U} [Finite X] [Fact p.Prime] (f : Filtration p D)
    (deep : H ≤ D d) (ρ : Motion U X) (through : ∃ t, D t ≤ ρ.ker) :
    (fixed ρ H).ncard ≡ Nat.card X [MOD p^(d+1)] := by
  sorry

section
variable {U A B R : Type} [Group U] [CommRing R] [AddCommGroup A] [AddCommGroup B] {D : ℕ → Subgroup U} {p : ℕ} [Fact p.Prime]
open Module

/-- Theorem 1, rational Betti numbers. -/
theorem rational_approximation [Module ℚ A] [Module ℚ B] (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U ℚ A B)
    (fin : ∀ i, FiniteDimensional ℚ (C.downstairs (D i))) :
    Approximates p D (fun H => finrank ℚ (C.downstairs H)) (fun d => p^d) := by
  sorry

/-- Theorem 1, Betti numbers modulo a distinct prime. -/
theorem prime_approximation {ℓ : ℕ} [Fact ℓ.Prime] [Module (ZMod ℓ) A] [Module (ZMod ℓ) B]
    (ne : ℓ ≠ p) (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U (ZMod ℓ) A B)
    (fin : ∀ i, FiniteDimensional (ZMod ℓ) (C.downstairs (D i))) :
    Approximates p D (fun H => finrank (ZMod ℓ) (C.downstairs H))
      (fun d => orderOf (ℓ : ZMod (p^(d+1)))) := by
  sorry

/-- Theorem 1, prime-to-p torsion. -/
theorem torsion_approximation [Module R A] [Module R B] (f : Filtration p D)
    (idx : ∀ i, (D i).FiniteIndex) (C : Deck U R A B)
    (fin : ∀ i, Finite (Away p (C.downstairs (D i)))) (hp : IsUnit (p:R)) :
    Approximates p D (fun H => Nat.card (Away p (C.downstairs H))) (fun d => p^(d+1)) := by
  sorry

/-- Theorem 1, passage to all descending open chains in an ambient compact group. -/
theorem compact_descent {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (b : Subgroup E → ℕ) {rate : ℕ → ℕ}
    (h : Approximates p D (fun H => b (H.map ι)) rate) :
    ∃ x : ℤ_[p], (∀ d m, p^m ∣ rate d → ∀ H, Open H → H ≤ (D d).map ι →
      (p:ℤ_[p])^m ∣ (b H : ℤ_[p])-x) ∧
      ∀ H : ℕ → Subgroup E, Descending H → Tendsto (fun i => (b (H i) : ℤ_[p])) atTop (𝓝 x) := by
  sorry

end

/-- Section 2, rank of the torus summands at cyclic depth n. -/
theorem sharp_rank (p : ℕ) [hp : Fact p.Prime] :
    let b := fun n => Module.finrank ℤ (CellH (torus p n))
    Tendsto (fun n => (b n : ℤ_[p])) atTop (𝓝 0) ∧
      ∀ d, (p:ℤ_[p])^d ∣ (b d : ℤ_[p]) ∧ ¬(p:ℤ_[p])^(d+1) ∣ (b d : ℤ_[p]) := by
  sorry

/-- Section 2, integral matrix with the required jump in nullity. -/
theorem sharp_prime {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) (d : ℕ) :
    ∃ M : Matrix (Fin (sizeAt p ℓ d)) (Fin (sizeAt p ℓ d)) ℤ,
      ∀ n : ℕ, nullity M ℓ (p^n) = if d < n then sizeAt p ℓ d else 0 := by
  sorry

/-- Section 2, exact depth of the torsion error for a mapping torus. -/
theorem sharp_torsion (p : ℕ) [Fact p.Prime] :
    let T := fun n => Nat.card (Away p (CellH (shift (slope p) p n)))
    ∃ x : ℤ_[p], Tendsto (fun n => (T n : ℤ_[p])) atTop (𝓝 x) ∧
      ∀ d, (p:ℤ_[p])^(d+1) ∣ (T d : ℤ_[p])-x ∧ ¬(p:ℤ_[p])^(d+2) ∣ (T d : ℤ_[p])-x := by
  sorry

section
variable {E A B R K : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [CommRing R] [Field K] [AddCommGroup A] [AddCommGroup B] {p : ℕ} [Fact p.Prime] {N H : ℕ → Subgroup E}

/-- Section 3, the transitive criterion for admissible actions. -/
theorem transitive_criterion (fg : DenseFG E) (ho : ∀ i, Open (H i)) :
    OrbitApprox p H ↔ TransitiveTest p H := by
  sorry

/-- Section 3, a normal neighbourhood basis passes the tests. -/
theorem basis_tests (v : VirtualBasis p N) (fg : DenseFG E) :
    TransitiveTest p N := by
  sorry

/-- Section 3, approximation for rational cohomology. -/
theorem transitive_rational [Module ℚ A] [Module ℚ B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E ℚ A B)
    (fin : ∀ i, FiniteDimensional ℚ (C.downstairs (N i))) :
    TestLimit p (fun H => finrank ℚ (C.downstairs H)) := by
  sorry

/-- Section 3, approximation for finite fields. -/
theorem transitive_finite [Finite K] [Module K A] [Module K B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E K A B)
    (fin : ∀ i, FiniteDimensional K (C.downstairs (N i)))
    (co : (Nat.card K).Coprime p) (unit : IsUnit (p:K)) :
    TestLimit p (fun H => finrank K (C.downstairs H)) := by
  sorry

/-- Section 3, approximation for prime-to-p torsion. -/
theorem transitive_torsion [Module R A] [Module R B]
    (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E R A B)
    (fin : ∀ i, Finite (Away p (C.downstairs (N i)))) (unit : IsUnit (p:R)) :
    TestLimit p (fun H => Nat.card (Away p (C.downstairs H))) := by
  sorry

end

/-- Section 2, the second cellular Betti numbers of the cyclic covers and sharpness. -/
theorem sharp_bouquet {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) (d : ℕ) :
    ∃ M : Matrix (Fin (sizeAt p ℓ d)) (Fin (sizeAt p ℓ d)) ℤ,
      (∀ n : ℕ, bouquetBetti M ℓ (p^n) = if d < n then sizeAt p ℓ d else 0) ∧
      Tendsto (fun n => (bouquetBetti M ℓ (p^n) : ℤ_[p])) atTop (𝓝 (sizeAt p ℓ d : ℤ_[p])) ∧
      ∀ a : ℕ, (p:ℤ_[p])^a ∣ (bouquetBetti M ℓ (p^d):ℤ_[p]) - sizeAt p ℓ d ↔
        p^a ∣ sizeAt p ℓ d := by
  sorry

/-- Theorem 2, comparison with the two coefficient rings. -/
theorem compare_coefficients {p : ℕ} [Fact p.Prime] {H : Subgroup (G p)} (ho : Open H) :
    bettiQ p H = b p H ∧ torsionLocalized p H = T p H := by
  sorry

/-- Theorem 2, cellular formulation with rational and localized coefficients, including the strengthened Farber condition. -/
theorem joint_limits (p : ℕ) [Fact p.Prime] :
    Residual p (GroupAt p) ∧ Function.Injective (embedding p (GroupAt p)) ∧
    (∀ N : ℕ → Subgroup (G p), Descending N → (∀ i, (N i).Normal) → Joint p N 0 1) ∧
    ∀ x y : ℤ_[p],
      ((∃ H : ℕ → Subgroup (G p), Descending H ∧ Joint p H x y) ↔ PrincipalUnit y) ∧
      (PrincipalUnit y → ∃ N H : ℕ → Subgroup (G p), CompletedTower p N H ∧ Joint p H x y ∧
        ∀ g : G p, g ≠ 1 → ∀ᶠ i in atTop, ∀ z, cosets (H i) g z ≠ z) := by
  sorry

section
open Cells
variable {U Γ E I J K : Type} [Group U] [Group Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {p : ℕ} [Fact p.Prime] [Finite J] {D : ℕ → Subgroup U} {N : ℕ → Subgroup E}

/-- Theorem 1 on cellular complexes, rational coefficients. -/
theorem cellular_rational (φ : Γ →* E) (dense : DenseRange φ)
    (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (f : Filtration p D)
    (W : Window Γ ℚ I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank ℚ (W.cohomology (H.comap φ))) (fun d => p^d) := by
  sorry

/-- Theorem 1 on cellular complexes, prime field coefficients. -/
theorem cellular_prime (φ : Γ →* E) (dense : DenseRange φ)
    (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (f : Filtration p D)
    {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ p) (W : Window Γ (ZMod ℓ) I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank (ZMod ℓ) (W.cohomology (H.comap φ)))
      (fun d => orderOf (ℓ : ZMod (p^(d+1)))) := by
  sorry

/-- Theorem 1 on cellular complexes, torsion over ℤ[1/p]. -/
theorem cellular_torsion (φ : Γ →* E) (dense : DenseRange φ)
    (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (f : Filtration p D)
    (W : Window Γ (integerAway p) I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => Nat.card (Submodule.torsion (integerAway p) (W.cohomology (H.comap φ))))
      (fun d => p^(d+1)) := by
  sorry

/-- Section 3, cellular approximation over the rationals. -/
theorem criterion_rational (φ : Γ →* E) (dense : DenseRange φ) (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ ℚ I J K) :
    TestLimit p (fun H => finrank ℚ (W.cohomology (H.comap φ))) := by
  sorry

/-- Section 3, cellular approximation over finite fields. -/
theorem criterion_finite (φ : Γ →* E) (dense : DenseRange φ) {L : Type} [Field L] [Finite L]
    (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ L I J K)
    (co : (Nat.card L).Coprime p) (unit : IsUnit (p:L)) :
    TestLimit p (fun H => finrank L (W.cohomology (H.comap φ))) := by
  sorry

/-- Section 3, cellular torsion over ℤ[1/p]. -/
theorem criterion_torsion (φ : Γ →* E) (dense : DenseRange φ) (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ (integerAway p) I J K) :
    TestLimit p (fun H => Nat.card (Submodule.torsion (integerAway p) (W.cohomology (H.comap φ)))) := by
  sorry

end

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Section 3, existence of the cofinal normal chain. -/
theorem virtual_basis (ve : Virtual p E) (fg : DenseFG E) :
    ∃ N : ℕ → Subgroup E, VirtualBasis p N := by
  sorry

/-- Section 3, every normal chain passes the tests. -/
theorem normal_criterion (ve : Virtual p E) (fg : DenseFG E) (T : ℕ → Subgroup E)
    (d : Descending T) (n : ∀ i, (T i).Normal) : TransitiveTest p T := by
  sorry

/-- Section 3, summability for admissible actions and the exact convergence criterion. -/
theorem cardinality_criterion (ve : Virtual p E) (fg : DenseFG E) :
    (∀ (I : Type) (L : I → Subgroup E), Admissible L →
      Summable (fun i => ((L i).index : ℤ_[p]))) ∧
    ∀ H : ℕ → Subgroup E, (∀ i, Open (H i)) → (Converges p H ↔ TransitiveTest p H) := by
  sorry

end

/-- Section 2, the standard cyclic model and its quotients. -/
theorem cyclic_model (p : ℕ) [hp : Fact p.Prime] :
    Filtration p (cyclicLevels p) ∧ Descending (cyclicLevels p) ∧
    ∀ n : ℕ, Function.Surjective (reduction p n) ∧ (cyclicLevels p n).index = p^n := by
  sorry

/-- Section 2, rank and torsion sharpness with the indicated coefficient rings. -/
theorem sharp_coefficients (p : ℕ) [Fact p.Prime] :
    let b := fun n => finrank ℚ (cellCoeff ℚ (torus p n))
    let T := fun n => Nat.card (Submodule.torsion (integerAway p)
      (cellCoeff (integerAway p) (shift (slope p) p n)))
    (Tendsto (fun n => (b n : ℤ_[p])) atTop (𝓝 0) ∧
      ∀ d, (p:ℤ_[p])^d ∣ (b d : ℤ_[p]) ∧ ¬(p:ℤ_[p])^(d+1) ∣ (b d : ℤ_[p])) ∧
    ∃ x : ℤ_[p], Tendsto (fun n => (T n : ℤ_[p])) atTop (𝓝 x) ∧
      ∀ d, (p:ℤ_[p])^(d+1) ∣ (T d : ℤ_[p])-x ∧ ¬(p:ℤ_[p])^(d+2) ∣ (T d : ℤ_[p])-x := by
  sorry

/-- Section 4, successive cellular coboundaries compose to zero. -/
theorem cellular_chain {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) (v : Y → ℤ) :
    differential α (gradient α v) = 0 := by
  sorry

/-- Section 4, no nonzero universal two-cycle for the displayed differential. -/
theorem universal_boundary (p : ℕ) [Fact p.Prime] (c : ∀ _i : Roles p, GroupAt p →₀ ℤ)
    (cycle : ∀ i e, ∑ y ∈ (c i).support,
      c i y * differential (A:=magnitude p i) (universalSheet p i) e y = 0) : c = 0 := by
  sorry

/-- The uniform subgroup step of Theorem 1. No torsion-freeness is needed. -/
theorem power_subgroups (p : ℕ) [Fact p.Prime] {U E : Type} [Group U] [Group E]
    [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TopologicalSpace E]
    (ι : U →* E) (inj : Function.Injective ι) (op : IsOpenMap ι) (fg : DenseFG U)
    (pro : ∀ x : U, x ≠ 1 → ∃ N : Subgroup U, Open N ∧ Basic p N ∧ x ∉ N)
    (pow : ∀ x y : U, (y*x)⁻¹*(x*y) ∈ (Subgroup.closure
      (Set.range fun z : U => z^(if p = 2 then p*p else p))).topologicalClosure) :
    ∃ D : ℕ → Subgroup U, (∀ i x, x ∈ D i ↔ ∃ z, z^(p^i) = x) ∧
      Filtration p D ∧ Descending (fun i => (D i).map ι) := by
  sorry

namespace Ordinary

/-- Inhomogeneous, unnormalized cocycles for the trivial action. -/
def cycles (B R : Type) [Group B] [CommRing R] : Submodule R (B → B → R) where
  carrier := {c | ∀ g h k, c h k - c (g*h) k + c g (h*k) - c g h = 0}
  zero_mem' := by intro g h k; simp
  add_mem' := by
    intro a b ha hb g h k
    simp only [Pi.add_apply]
    linear_combination ha g h k + hb g h k
  smul_mem' := by
    intro r a ha g h k
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,← mul_add,ha g h k,mul_zero]

def cob (B R : Type) [Group B] [CommRing R] : (B → R) →ₗ[R] cycles B R where
  toFun f := ⟨fun g h => f h - f (g*h) + f g,by
    intro g h k
    simp only [mul_assoc]
    ring⟩
  map_add' f g := by
    apply Subtype.ext; funext a b
    change (f b+g b) - (f (a*b)+g (a*b)) + (f a+g a) =
      (f b - f (a*b) + f a) + (g b - g (a*b) + g a)
    ring
  map_smul' r f := by
    apply Subtype.ext; funext a b
    change (r*f b) - r*f (a*b) + r*f a = r*(f b-f (a*b)+f a)
    ring

abbrev H2 (B R : Type) [Group B] [CommRing R] := (cycles B R) ⧸ LinearMap.range (cob B R)

end Ordinary

/-- For every subgroup and trivial coefficients over any commutative ring,
the degree-two cellular answer is ordinary group cohomology. -/
theorem bar_comparison (p : ℕ) [Fact p.Prime] (K : Subgroup (GroupAt p))
    (R : Type) [CommRing R] : Nonempty (Ordinary.H2 K R ≃ₗ[R]
      (∀ i : Roles p, cellCoeff R (A:=magnitude p i) (actionAt K i))) := by
  sorry

end NonNormalTower
