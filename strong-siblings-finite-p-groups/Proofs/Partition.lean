module
public import Proofs.Proper
@[expose] public section
noncomputable section
namespace StrongSiblings.Partition
variable {X Y I J C : Type} [Finite X] [Finite Y] [Finite I] [Finite J]

theorem constant (f : X → I) (m : ℕ) (h : ∀ i, Nat.card {x // f x = i} = m) :
    Nat.card X = Nat.card I * m := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite X
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_eq_fintype_card,
    Fintype.card_sigma,Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card,h]
  simp [Nat.card_eq_fintype_card]

theorem filter (f : X → I) (l : I → C) (c : C) (w : C → ℕ)
    (h : ∀ i, Nat.card {x // f x = i} = w (l i)) :
    Nat.card {x // l (f x) = c} = Nat.card {i // l i = c} * w c := by
  let F : {x // l (f x) = c} → {i // l i = c} := fun a => ⟨f a.val,a.property⟩
  apply constant F
  intro i
  let e : {a // F a = i} ≃ {x // f x = i.val} :=
    { toFun := fun a => ⟨a.val.val,congrArg Subtype.val a.property⟩
      invFun := fun x => ⟨⟨x.val,(congrArg l x.property).trans i.property⟩,Subtype.ext x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,h,i.property]

theorem regroup (f : X → I) (g : Y → J) (l : I → C) (r : J → C) (w : C → ℕ)
    (hw : ∀ c, 0 < w c) (h : ∀ i, Nat.card {x // f x = i} = w (l i))
    (k : ∀ j, Nat.card {y // g y = j} = w (r j))
    (E : X ≃ Y) (He : ∀ x, r (g (E x)) = l (f x)) :
    ∃ T : X ≃ Y, (∀ x, r (g (T x)) = l (f x)) ∧ ∀ x y, (g (T x) = g (T y) ↔ f x = f y) := by
  have HC (c : C) : Nonempty ({i // l i = c} ≃ {j // r j = c}) := by
    apply Finite.card_eq.mp
    apply Nat.eq_of_mul_eq_mul_right (hw c)
    rw [← filter f l c w h,← filter g r c w k]
    exact Nat.card_congr (E.subtypeEquiv fun x => by rw [He])
  let A := Equiv.ofFiberEquiv (fun c => (HC c).some)
  have ha (i : I) : r (A i) = l i := Equiv.ofFiberEquiv_map _ i
  have HB (i : J) : Nonempty ({x // A (f x) = i} ≃ {y // g y = i}) := by
    obtain ⟨i,rfl⟩ := A.surjective i
    apply Finite.card_eq.mp
    rw [k,ha,← h]
    exact Nat.card_congr ((Equiv.refl X).subtypeEquiv fun x => A.injective.eq_iff)
  let T := Equiv.ofFiberEquiv (f := A ∘ f) (g := g) (fun i => (HB i).some)
  have ht (x : X) : g (T x) = A (f x) := Equiv.ofFiberEquiv_map (f := A ∘ f) _ _
  exact ⟨T,fun x => by rw [ht,ha], fun x y => by rw [ht,ht,A.injective.eq_iff]⟩

