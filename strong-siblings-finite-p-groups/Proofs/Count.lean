module
public import Proofs.Backshift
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

def iso (D : Data p K) : Setoid K where
  r x y := Nonempty (D.G x ≃* D.G y)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩,fun h => ⟨h.some.symm⟩,fun h k => ⟨h.some.trans k.some⟩⟩
abbrev Family (D : Data p K) := Quotient (iso D)
variable (D)
theorem card_triple (p : ℕ) [Fact p.Prime] : Nat.card (Triple p) = p^3 := by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_zmod]; ring

theorem upper (hd : 3 ≤ D.B.dim) :
    Nat.card (Family D) * p^3 ≤ Nat.card K := by
  let f : Family D × Triple p → K := fun x => x.1.out + D.poly x.2
  have H (x : Family D × Triple p) : Quotient.mk (iso D) (f x) = x.1 :=
    (Quotient.sound (s := iso D) (a := f x) (b := x.1.out)
      ⟨(shiftEquiv D _ _).symm⟩).trans (Quotient.out_eq _)
  have hi : Function.Injective f := by
    intro x y he
    have H1 : x.1 = y.1 := by rw [← H x,← H y,he]
    apply Prod.ext H1
    apply D.poly_inj hd
    change x.1.out + D.poly x.2 = y.1.out + D.poly y.2 at he
    rw [H1] at he
    exact add_left_cancel he
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,card_triple] at hc
  exact hc

theorem lower (hd : 3 ≤ D.B.dim) :
    Nat.card K ≤ Nat.card (Family D) * multiplicity p K * p^3 := by
  classical
  let C (x : K) := Quotient.mk (iso D) x
  have H (x : K) : Nonempty (D.G x ≃* D.G (C x).out) :=
    Quotient.exact (Quotient.out_eq (C x)).symm
  let F (x : K) := (H x).some
  choose σ hσ using fun x => period_σ (F x)
  let f (x : K) := (C x,σ x)
  have he (x y : K) (h : f x = f y) : ∃ t, x = y + D.poly t := by
    have H (x : K) : ∃ G : D.G x ≃* D.G (f x).1.out, ∀ z, Inter G z ((f x).2.val z) :=
      ⟨F x,hσ x⟩
    have hx := H x
    rw [h] at hx
    obtain ⟨J,hJ⟩ := hx
    exact shift _ hd (same_type J (F y) hJ (hσ y))
  let rep (b : Family D × Types p K) := if h : ∃ x, f x = b then h.choose else (0 : K)
  have hre (x : K) : f (rep (f x)) = f x := by
    have hx : ∃ y, f y = f x := ⟨x,rfl⟩
    unfold rep; rw [dite_eq_left hx]
    exact hx.choose_spec
  let g : (Family D × Types p K) × Triple p → K := fun i => rep i.1 + D.poly i.2
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨t,ht⟩ := he x _ (hre x).symm
    exact ⟨(f x,t),ht.symm⟩
  have hc := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_prod,Nat.card_prod,card_triple] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ types_bound))

