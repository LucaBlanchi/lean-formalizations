module

public import Proofs.PencilCount
public import Proofs.Negative
public import Proofs.Shapiro
public import Proofs.CoRight
public import Proofs.CyclicLift

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]


def Basic {V : Type} [AddCommGroup V] (f : D → V → V) (X : Type) [Group X] :=
  ∃ e : X ≃ V × D, ∀ x y, e (x*y) = ((e x).1 + f (e x).2 (e y).1,(e x).2 * (e y).2)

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

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

variable [Finite Q] (R : Subgroup Q) (t : R →* D)
  {l s c m : ℕ}

abbrev pad (Q : Type) [Group Q] (p c : ℕ) [Fact p.Prime] :=
  Act.trivial Q (Multiplicative (Fin c → ZMod p))

omit [Finite Q] in
lemma pad_card : Nat.card (pad Q p c) = p^c := by
  change Nat.card (Fin c → ZMod p) = _
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin]

lemma induced (a : K) :
    Induced p c R t (A.shear a) (A.plus R t (pad Q p c) a).Split := by
  refine ⟨⟨fun x => ((⟨x.left.1.val,x.left.1.property⟩,x.left.2),x.right),
    fun y => ⟨(⟨y.1.1.val,y.1.1.property⟩,y.1.2),y.2⟩,fun _ => rfl,fun _ => rfl⟩,?_⟩
  exact fun _ _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩

lemma extension (a : K) (hd : p ∣ m) (hk : ∀ x : A.V, m • x = 0) :
    SplitExtension Q m (A.plus R t (pad Q p c) a).Split := by
  have hp : (pad Q p c).Killed m := by
    intro x
    change m • (show Fin c → ZMod p from x) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_smul]
  apply Act.split_extension (A := A.plus R t (pad Q p c) a)
  intro x
  apply Prod.ext
  · apply Subtype.ext
    funext q
    exact hk (x.1.val q).toAdd
  · exact hp.regular _

lemma order (a : K) (h : Nat.card A.V = p^(2*n)) :
    Nat.card (A.plus R t (pad Q p c) a).Split =
      ((p^(2*n))^R.index * (p^c)^Nat.card Q) * Nat.card Q := by
  rw [SemidirectProduct.card]
  change Nat.card (A.ind R t a × (Q → pad Q p c)) * Nat.card Q = _
  rw [Nat.card_prod,Nat.card_fun,pad_card,ind,Act.Orbit.coCard]
  rw [show Nat.card ((A.action a).restrict t) = _ from h]


lemma assemble [Finite D] [Fintype K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n)
    (ht : Function.Surjective t) (hc : Nat.card Q < p^c)
    (hd : p ∣ m) (hk : ∀ x : A.V, m • x = 0)
    (hs : Nat.card A.V * Nat.card D = p^s)
    (hl : ∀ (T : Type) [Group T] [Finite T] (x y : Degree p n K),
      ¬p^l ∣ Nat.card T → ∀ r : T →* D, (A.action x.val).left r = (A.action y.val).left r) :
    Quantitative p n c l s m R t A.shear := by
  let U := pad Q p c
  have hu : Nat.card Q < Nat.card U := by rwa [show Nat.card U = _ from pad_card]
  have hv : Nat.card A.V = p^(2*n) := by
    rw [A.card,Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,h,two_mul,pow_add]
  refine ⟨fun i => (A.action i.val).Split,fun i => (A.plus R t U i.val).Split,
    inferInstance,inferInstance,inferInstance,inferInstance,fun i => ⟨?_,A.induced R t i.val,
      A.extension R t i.val hd hk,?_,A.order R t i.val hv⟩,?_,select h,
    irr_count hn h (select h).choose (select h).choose_spec,fun a => A.many R t U a ht h hu⟩
  · exact ⟨⟨fun x => (x.left.toAdd,x.right),fun x => ⟨Multiplicative.ofAdd x.1,x.2⟩,
      fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
  · rw [SemidirectProduct.card]
    exact hs
  intro i j
  constructor
  · intro T _ _
    exact ⟨fun hT => of_left (hl T i j hT),fun hT =>
      A.right_direct hn h i j (by rwa [hs])⟩
  intro T _ _
  constructor
  · intro hT
    apply of_left
    intro r
    rw [plus,plus,Act.left_prod,Act.left_prod]
    congr 1
    refine Act.Orbit.co_left_eq R ((A.action i.val).restrict t) r ((A.action j.val).restrict t) rfl ?_
    intro S e
    exact hl S i j (fun hd => hT (hd.trans S.card_subgroup_dvd_card)) (t.comp e)
  intro hT
  apply of_right
  intro r B
  rw [plus,plus,Act.right_prod,Act.right_prod,ind,ind,Act.Orbit.co_right,Act.Orbit.co_right]
  exact congrArg (· * _) (A.right_all hn h i j t ht _ _ (by rwa [hs]))

end Pencil
end TwoProfiles.Families
