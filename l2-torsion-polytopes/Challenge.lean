module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public noncomputable section

namespace FoxPolytopes

open Monoid Classical List

variable {A G H : Type} [Group A] [Group G] [CommGroup H]

abbrev Cyclic := Multiplicative ℤ
abbrev Free (A : Type) [Group A] := Coprod A Cyclic
abbrev RingOf (G : Type) := MonoidAlgebra ℤ G

def y (A : Type) [Group A] : Free A := Coprod.inr (Multiplicative.ofAdd (1:ℤ))

def IsFox (ρ : Free A →* G) (d : Free A → RingOf G) :=
  (∀ a, d (Coprod.inl a) = 0) ∧ d (y A) = 1 ∧
  ∀ x z, d (x*z) = d x + MonoidAlgebra.of ℤ G (ρ x) * d z

def sign (b : Bool) : ℤ := if b then 1 else -1

def total {X : Type} (l : List (X × Bool)) := (l.map (fun p => sign p.2)).sum

def factor (p : A × Bool) : Free A := Coprod.inl p.1 * y A ^ sign p.2 * (Coprod.inl p.1)⁻¹

def relator (l : List (A × Bool)) : Free A := (l.map factor).prod

abbrev Kernel (l : List (A × Bool)) := Subgroup.normalClosure {relator l}
abbrev Final (l : List (A × Bool)) := Free A ⧸ Kernel l
def quotient (l : List (A × Bool)) : Free A →* Final l := QuotientGroup.mk' (Kernel l)
def base (l : List (A × Bool)) : A →* Final l := (quotient l).comp Coprod.inl

def retract (l : List (A × Bool)) : Final l →* A :=
  QuotientGroup.lift _ Coprod.fst (Subgroup.normalClosure_le_normal (by
    rintro g (rfl : g = relator l)
    change Coprod.fst (relator l) = 1
    unfold relator
    rw [map_list_prod,List.map_map]
    exact List.prod_eq_one (by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      simp [factor,y])))

def AbelianMap (π : A →* H) :=
  Function.Surjective π ∧ ∀ (C : Type) [CommGroup C] (f : A →* C), ∃ g : H →* C, g.comp π = f

abbrev Syll (A : Type) := A ⊕ Cyclic

def invert : Syll A → Syll A := Sum.map (·⁻¹) (·⁻¹)
def dual (w : List (Syll A)) := w.reverse.map invert

def embed : Syll A → Free A := Sum.elim Coprod.inl Coprod.inr
def read (w : List (Syll A)) : Free A := (w.map embed).prod

def trail (a z : A) (s : Bool) : List (A × Bool) → List (Syll A)
  | [] => [.inr (Multiplicative.ofAdd (sign s)),.inl (a⁻¹*z)]
  | (x,t)::l =>
    .inr (Multiplicative.ofAdd (sign s)) :: .inl (a⁻¹*x) :: trail x z t l

def cycle : List (A × Bool) → List (Syll A)
  | [] => []
  | (a,s)::l => trail a a s l

def color {B : Type} : Syll B → Bool := Sum.elim (fun _ => true) (fun _ => false)

def occurs (w u : List (Syll A)) := w ~r u ∨ dual w ~r u

def complement (s t : Syll A) : List (Syll A) :=
  if s = t then [] else
    match s,t with
    | .inl a,.inl b => [.inl (a*b⁻¹)]
    | .inr a,.inr b => [.inr (a*b⁻¹)]
    | _,_ => []

/-- A cyclic permutation of either orientation with the initial syllable optionally
split across the ends. Even trivial choices of the new initial syllable are allowed. -/
def weak (w r : List (Syll A)) :=
  ∃ (s t : Syll A) (u : List (Syll A)), occurs w (s::u) ∧ color s = color t ∧
    r = t :: (u ++ complement s t)

/-- The last syllable can merge in a weak reduction, so we impose no condition on it. -/
def overlap {B : Type} (p r : List B) := p.dropLast <+: r

def small (w : List (Syll A)) :=
  ∀ (r r' p : List (Syll A)), weak w r → weak w r' → r ≠ r' →
    overlap p r → overlap p r' → p.length ≤ 3 ∧ 6*p.length < r.length

def reduced (w : List (Syll A)) :=
  (∀ s ∈ w, embed s ≠ 1) ∧
  ∀ s t u, occurs w (s::t::u) → color s ≠ color t

def notFactor (r : Free A) :=
  (∀ (g : Free A) (a : A), r ≠ g * Coprod.inl a * g⁻¹) ∧
  (∀ (g : Free A) (z : Cyclic), r ≠ g * Coprod.inr z * g⁻¹)

open MonoidAlgebra in
def augmentation (G : Type) [Group G] := lift ℤ ℤ G (1 : G →* ℤ)

open MonoidAlgebra in
def Exact (f : G →* H) (V : Finset H) (q : RingOf G) :=
  augmentation G q = 1 ∧ q.coeff.support.image f = V ∧
  (mapDomainRingHom ℤ f q).coeff.support = V

def Good (π : A →* H) (V : Finset H) (l : List (A × Bool)) :=
  total l = 1 ∧
  (∀ (g : Free A) (n : ℕ), relator l = g^n → n = 1) ∧ notFactor (relator l) ∧
  Function.LeftInverse (retract l) (base l) ∧
  AbelianMap (π.comp (retract l)) ∧
  (∃ g : Free A, read (cycle l) = g⁻¹ * relator l * g) ∧
  30 ≤ (cycle l).length ∧ reduced (cycle l) ∧ small (cycle l) ∧
  (∃ d, IsFox (quotient l) d) ∧
  ∀ d, IsFox (quotient l) d → Exact (π.comp (retract l)) V (d (relator l))

abbrev Gen (ι : Type) := Bool ⊕ ι

def relation (ι : Type) : FreeGroup (Gen ι) :=
  FreeGroup.of (.inl false) ^ 2 * (FreeGroup.of (.inl true) ^ 3)⁻¹
def loop {ι : Type} (i : ι) : FreeGroup (Gen ι) :=
  let x := FreeGroup.of (.inr i : Gen ι)
  let z := FreeGroup.of (.inl false : Gen ι) ^ 2
  x * z * (z * x)⁻¹

def relations (ι : Type) := insert (relation ι) (Set.range (@loop ι))
abbrev Model (ι : Type) := PresentedGroup (relations ι)
abbrev Lattice (ι : Type) := Option ι → Cyclic

variable {ι : Type}
def a (ι : Type) : Model ι := PresentedGroup.of (.inl false)
def b (ι : Type) : Model ι := PresentedGroup.of (.inl true)
def x (i : ι) : Model ι := PresentedGroup.of (.inr i)

def extendModel {D : Type} [Group D] (u v : D) (f : ι → D) (hr : u^2 = v^3)
    (hx : ∀ i, f i * u^2 = u^2 * f i) : Model ι →* D :=
  PresentedGroup.toGroup (f:=Sum.elim (fun t : Bool => if t then v else u) f) (by
    intro w hw
    rcases hw with e|⟨i,rfl⟩
    · change w = relation ι at e
      rw [e]; simp [relation,hr]
    · simp [loop,hx])

def basis (j : Option ι) : Lattice ι :=
  Pi.mulSingle j (Multiplicative.ofAdd (1:ℤ))

def coord (ι : Type) : Model ι →* Lattice ι :=
  extendModel (basis none ^ 3) (basis none ^ 2) (fun i => basis (some i))
    (by rw [← pow_mul,← pow_mul]) (fun _ => mul_comm _ _)

abbrev Letters (ι : Type) := Option (Gen ι)

/-- §3. Abstract criterion for a group mapping onto its torsion-free abelianization. -/
theorem general_support [IsMulTorsionFree H] (π : A →* H)
    (hπ : AbelianMap π) (c : A) (hc : π c = 1) (hi : Function.Injective (fun n : ℕ => c^n))
    (V : Finset H) (hV : 2 ≤ V.card) : ∃ l, Good π V l := by
  sorry

/-- §3. The algebraic core of Lemma 2 in rank card ι + 1. -/
theorem prescribe_support (ι : Type) [Fintype ι] (V : Finset (Lattice ι)) (hV : 2 ≤ V.card) :
    AbelianMap (coord ι) ∧ Group.IsFinitelyPresented (Model ι) ∧
    ∃ l, Good (coord ι) V l ∧ Group.IsFinitelyPresented (Final l) := by
  sorry

/-- §3. Uniform number of generators and relators, independent of the prescribed support. -/
theorem presentation_bound {ι : Type} [Fintype ι] (l : List (Model ι × Bool)) :
    Fintype.card (Letters ι) = Fintype.card ι + 3 ∧
    ∃ S : Set (FreeGroup (Letters ι)), S.Finite ∧ S.ncard ≤ Fintype.card ι + 2 ∧
      Nonempty (Final l ≃* PresentedGroup S) := by
  sorry

/-- §4. Arbitrary projected supports of elements of augmentation one. -/
theorem handle_coefficient (π : G →* H) (hπ : Function.Surjective π)
    (V : Finset H) (hV : V.Nonempty) :
    ∃ q, Exact π V q := by
  sorry

end FoxPolytopes
