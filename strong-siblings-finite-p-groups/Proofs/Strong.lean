module
public import Proofs.Match
public import Proofs.Count
public import Proofs.Chars
public import Proofs.Power
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}


def ClassTwo (H : Type) [Group H] : Prop :=
  Subgroup.center H ≠ ⊤ ∧ ∀ z : H, z ∈ Subgroup.center H ↔ ∃ x y : H, x*y*x⁻¹*y⁻¹ = z

def SameRows {H J : Type} [Group H] [Group J] (E : H ≃ J) : Prop :=
  ∀ (k V : Type) [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k H V) [ρ.IsIrreducible],
    ∃ σ : Representation k J V, σ.IsIrreducible ∧
      ∀ x, LinearMap.trace k V (ρ x) = LinearMap.trace k V (σ (E x))

def Brauer (H J : Type) [Group H] [Group J] : Prop :=
  ∃ E : H ≃ J, (∀ x y, IsConj x y ↔ IsConj (E x) (E y)) ∧
    (∀ x (n : ℕ), IsConj (E (x^n)) ((E x)^n)) ∧ SameRows E ∧ SameRows E.symm

def Strong (H J : Type) [Group H] [Group J] : Prop :=
  IsEmpty (H ≃* J) ∧ Brauer H J ∧
  (∃ F : Proper H ≃ Proper J, (∀ U, Similar U.val (F U).val) ∧
    ∀ U T, SC U.val T.val ↔ SC (F U).val (F T).val) ∧
  (∃ Q : divisors H ≃ divisors J, ∀ N, Nonempty ((H ⧸ N.val) ≃* (J ⧸ (Q N).val)))

def SiblingFamily (p n m : ℕ) : Prop :=
  ∃ (H : Fin m → Type) (g : ∀ i, Group (H i)),
    letI : ∀ i, Group (H i) := g

    (∀ i, Finite (H i) ∧ Nat.card (H i) = p^(4*n+4) ∧ ClassTwo (H i)) ∧
      ∀ i j, i ≠ j → Strong (H i) (H j)

theorem classTwo (D : Data p K) (d : K) : ClassTwo (D.G d) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : K × K)
  obtain ⟨x,hx⟩ := π_surj (D := D) (d := d) v
  have hn : x.π ≠ 0 := hx ▸ hv
  constructor
  · intro h
    have H := (central_iff x).mp (by rw [h]; trivial)
    exact hn (by simp [π,H])
  intro z
  rw [central_iff]
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := b_prim hn z.z
    exact ⟨x,y,hy.trans (G.ext hz.symm rfl)⟩
  rintro ⟨x,y,rfl⟩
  rw [comm]; rfl

theorem sibling (D : Data p K) (d e : K) (hne : IsEmpty (D.G d ≃* D.G e)) :
    Strong (D.G d) (D.G e) := by
  obtain ⟨E,hE⟩ := rawMatch D d e
  refine ⟨hne,?_,regroup (Nat.card_congr (changeLift D d e)) E hE,quotients D d e⟩
  refine ⟨changeLift D d e, fun x y => ⟨conj_cl x y,fun h => ?_⟩,
    fun x n => cl_power x n,?_,?_⟩
  · exact conj_cl (e := d) (changeLift D d e x) (changeLift D d e y) h
  · intro k V _ _ _ _ _ ρ _
    exact chars ρ e
  intro k V _ _ _ _ _ ρ _
  exact chars ρ d

theorem group_order (D : Data p K) (d : K) (n : ℕ) (h : Nat.card K = p^n) :
    Nat.card (D.G d) = p^(4*n+4) := by
  rw [Nat.card_congr coord,Nat.card_eq_fintype_card] 
  rw [Nat.card_eq_fintype_card] at h
  simp only [V,Z,W,Fintype.card_prod,TruncatedWittVector.card,ZMod.card,h]
  rw [pow_add,mul_comm 4 n,pow_mul]; ring

theorem family (D : Data p K) (n : ℕ) (h : Nat.card K = p^n) :
    SiblingFamily p n (Nat.card (Family D)) := by
  let E := (Finite.equivFin (Family D)).symm
  let a := fun i => (E i).out
  refine ⟨fun i => D.G (a i),fun i => inferInstance,fun i =>
    ⟨inferInstance,group_order D (a i) n h,classTwo D (a i)⟩,fun i j hne => ?_⟩
  apply sibling
  constructor
  intro F
  apply hne
  apply E.injective
  exact (Quotient.out_eq (E i)).symm.trans ((Quotient.sound (s := iso D)
    (a := a i) (b := a j) ⟨F⟩).trans (Quotient.out_eq _))

