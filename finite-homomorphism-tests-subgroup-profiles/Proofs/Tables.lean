module

public import Proofs.Pieces
public import Mathlib.Data.Fintype.Sigma

@[expose] public noncomputable section

namespace TwoProfiles.Tests

variable {Q G H : Type} [Group G] [Group H] {b : ℕ}

abbrev Table (Q : Type) (n : ℕ) :=
  (Fin n → Fin n → Fin n) × (Q → Fin n → Fin n) × (Q → Q → Fin n)

abbrev Tables (Q : Type) (b : ℕ) := Σ n : Fin (b+1), Table Q n

def labeling [Finite G] (h : Nat.card G ≤ b) :
    G ≃ Fin (⟨Nat.card G,Nat.lt_succ_of_le h⟩ : Fin (b+1)).val := by
  let _ := Fintype.ofFinite G
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

def table {n : ℕ} (e : G ≃ Fin n) (a : Q → G → G) (c : Q → Q → G) : Table Q n :=
  (fun x y => e (e.symm x * e.symm y),fun q x => e (a q (e.symm x)),fun q r => e (c q r))

lemma tables_eq {i j : Fin (b+1)} (e : G ≃ Fin i) (f : H ≃ Fin j)
    (a : Q → G → G) (a' : Q → H → H) (c : Q → Q → G) (c' : Q → Q → H)
    (he : (⟨i,table e a c⟩ : Tables Q b) = ⟨j,table f a' c'⟩) :
    ∃ r : G ≃* H, (∀ q x, r (a q x) = a' q (r x)) ∧ ∀ q t, r (c q t) = c' q t := by
  obtain ⟨rfl,he⟩ := Sigma.mk.inj he
  obtain ⟨hm,ha,hc⟩ := Prod.mk.inj (eq_of_heq he) |>.imp_right Prod.mk.inj
  let r : G ≃* H := {
    toEquiv := e.trans f.symm
    map_mul' x y := by
      have ht := congrFun (congrFun hm (e x)) (e y)
      apply f.injective
      change f (f.symm (e (x*y))) = f (f.symm (e x) * f.symm (e y))
      simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using ht }
  refine ⟨r,?_,?_⟩
  · intro q x
    have ht := congrFun (congrFun ha q) (e x)
    change f.symm (e (a q x)) = a' q (f.symm (e x))
    rw [Equiv.symm_apply_eq]
    simpa only [Equiv.symm_apply_apply] using ht
  · intro q t
    exact f.symm_apply_eq.mpr (congrFun (congrFun hc q) t)

variable [Group Q]

def Act.code (A : Act Q) (h : Nat.card A ≤ b) (c : Q → Q → A) : Tables Q b :=
  ⟨⟨Nat.card A,Nat.lt_succ_of_le h⟩,table (labeling h) (fun q => A.ρ q) c⟩

lemma Act.code_eq {A B : Act Q} {h : Nat.card A ≤ b} {h' : Nat.card B ≤ b}
    {c : Q → Q → A} {c' : Q → Q → B}
    (e : A.code h c = B.code h' c') :
    ∃ r : A ≃* B, A.Respects B r ∧ ∀ q t, r (c q t) = c' q t :=
  tables_eq (labeling h) (labeling h') (fun q => A.ρ q) (fun q => B.ρ q) c c' e

/-- Finite representatives, without imposing a universe bound on the type of lists. -/
structure FG where
  G : Type
  [group : Group G]
  [fin : Finite G]
attribute [instance] FG.group FG.fin
instance : CoeSort FG Type := ⟨FG.G⟩

def FG.code (D : FG) (h : Nat.card D ≤ b) : Tables Empty b :=
  ⟨⟨Nat.card D,Nat.lt_succ_of_le h⟩,table (labeling h) Empty.elim Empty.elim⟩

lemma FG.finite_list (b : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (D : I → FG),
      ∀ (T : Type) [Group T] [Finite T], Nat.card T ≤ b → ∃ i, Nonempty (T ≃* D i) := by
  classical
  let P (k : Tables Empty b) := ∃ (D : FG) (h : Nat.card D ≤ b), D.code h = k
  let I := {k // P k}
  refine ⟨I,Fintype.ofFinite I,fun i => i.2.choose,?_⟩
  intro T _ _ h
  let D : FG := ⟨T⟩
  let i : I := ⟨D.code h,D,h,rfl⟩
  obtain ⟨hh,e⟩ := i.2.choose_spec
  obtain ⟨r,_,_⟩ := tables_eq (labeling h) (labeling hh) Empty.elim Empty.elim
    Empty.elim Empty.elim (b := b) (Q := Empty) (i := ⟨_,Nat.lt_succ_of_le h⟩)
    (j := ⟨_,Nat.lt_succ_of_le hh⟩) e.symm
  exact ⟨i,⟨r⟩⟩

end TwoProfiles.Tests
