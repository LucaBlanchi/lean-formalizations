module
public import Proofs.Reconstruct
public import Proofs.Block
@[expose] public section
noncomputable section
namespace Alexander
open Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

open Function
open scoped Classical
variable (r : A →+ A) (s : B →+ B)
omit [AddCommGroup A] [AddCommGroup B] [Fintype I] in
theorem card_split (P : (I → A × B) → Prop) (Q : (I → A) → Prop) (R : (I → B) → Prop)
    (e : ∀ x, P x ↔ Q (Prod.fst ∘ x) ∧ R (Prod.snd ∘ x)) :
    Nat.card {x // P x} = Nat.card {x // Q x} * Nat.card {x // R x} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun x => (⟨_,((e _).mp x.property).1⟩,⟨_,((e _).mp x.property).2⟩)
    invFun := fun x => ⟨fun i => (x.1.val i,x.2.val i), (e _).mpr ⟨x.1.property,x.2.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem test_pair (X : Matrix I I ℤ) :
    test (r.prodMap s) X = test r X * test s X := by
  unfold test
  apply card_split; intro x
  simp [Prod.ext_iff,dot,Prod.fst_sum,Prod.snd_sum, forall_and]

theorem colors_pair (X : Matrix I I ℤ) :
    colors (r.prodMap s) X = colors r X * colors s X := by
  unfold colors
  rw [Nat.card_prod, mul_mul_mul_comm (Nat.card A) _ (Nat.card B)]
  apply congrArg (Nat.card A * Nat.card B * ·)
  apply card_split; intro x
  simp [funext_iff,Prod.ext_iff,mat_eq,Prod.fst_sum,Prod.snd_sum, forall_and]

theorem color_transfer (h : same r s) (V : Matrix I I ℤ) :
    colors r V = colors s V := by
  obtain ⟨e,he⟩ := h
  have eq (x : I → A) : mat r V x = 0 ↔ mat s V (e ∘ x) = 0 := by
    simp only [funext_iff, Pi.zero_apply, mat_eq, Function.comp_apply]
    apply forall_congr'; intro i
    rw [← e.map_eq_zero_iff]
    simp only [map_sum,map_add,map_zsmul,map_sub,he]
  unfold colors
  rw [Nat.card_congr e.toEquiv]
  apply congrArg (_ * ·)
  exact Nat.card_congr ((Equiv.arrowCongr (Equiv.refl I) e.toEquiv).subtypeEquiv eq)

variable [Fintype A] [Fintype B]
theorem colors_sq (V : Matrix I I ℤ) :
    colors (doubleR r) V = colors r V * colors r V := by
  rw [doubleR,colors_pair]
  congr 1
  unfold colors
  rw [kernelTranspose _ _ (pairing r V),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    AddChar.card_eq,Nat.card_eq_fintype_card]

theorem bij_double (hr : Bijective r) (hu : Bijective (mirror r)) :
    Bijective (doubleR r) := by
  have h : Injective (dual r) := by
    intro x y he
    apply AddChar.ext; intro z
    obtain ⟨w,rfl⟩ := hu.2 z
    exact DFunLike.congr_fun he w
  exact Finite.injective_iff_bijective.mp fun x y e =>
    Prod.ext (hr.1 (congrArg Prod.fst e)) (h (congrArg Prod.snd e))

theorem classification (hr : Bijective r) (hu : Bijective (mirror r))
    (hs : Bijective s) (hv : Bijective (mirror s)) :
    equivalent r s ↔ same (doubleR r) (doubleR s) := by
  constructor
  · intro h
    have hc : Nat.card A = Nat.card B := by
      have e := h Empty 0 (by simp)
      have t {D : Type} [AddCommGroup D] (u : D →+ D) :
          colors u (0 : Matrix Empty Empty ℤ) = Nat.card D := by
        unfold colors
        have a : Nonempty {x // mat u (0 : Matrix Empty Empty ℤ) x = 0} := ⟨⟨0,map_zero _⟩⟩
        rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,a⟩,mul_one]
      rwa [t,t] at e
    apply reconstruct _ _ (bij_double r hr hu) (bij_double s hs hv)
    · simp [AddChar.card_eq,Nat.card_eq_fintype_card] at hc ⊢
      rw [hc]
    intro J _ _ X
    have e := h _ (special X) (special_det X)
    rw [special_count,special_count,dual_count,dual_count,hc] at e
    rw [doubleR,doubleR,test_pair,test_pair]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos e
  · intro h J _ _ V _
    have e := color_transfer _ _ h V
    rw [colors_sq,colors_sq] at e
    nlinarith
end Alexander
