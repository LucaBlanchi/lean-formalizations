module
public import Proofs.Pencil.Thin
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

scoped instance formGroup : AddCommGroup (Form K V) := @Submodule.addCommGroup K (V →ₗ[K] V →ₗ[K] K) _ _ _ (alternating K V)

scoped instance formFinite [Finite K] [Finite V] : Finite (Form K V) :=
  Finite.of_injective (fun a : Form K V => fun x y => a.val x y)
    (fun _ _ h => Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => congrFun (congrFun h x) y))

def num {X : Type} (P : X → Prop) := Nat.card {x // P x}
def flag (P : Prop) : ℕ := if P then 1 else 0

variable {X Y : Type}
theorem sum_flag [Fintype X] (P : X → Prop) :
    ∑ x, flag (P x) = num P := by
  unfold num
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  rfl

theorem num_mono [Finite X] {P Q : X → Prop} (h : ∀ x, P x → Q x) : num P ≤ num Q :=
  Nat.card_le_card_of_injective (fun x => ⟨x.val,h x.val x.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun z : {x // Q x} => z.val) e))

theorem num_le [Finite X] (P : X → Prop) : num P ≤ Nat.card X :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem num_comp [Finite X] [Finite Y] (e : X ≃ Y) (P : Y → Prop) :
    num (fun x => P (e x)) = num P := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← sum_flag,← sum_flag]
  exact e.sum_comp (fun y => flag (P y))

theorem num_split [Finite X] (P Q : X → Prop) :
    num (fun x => P x ∧ Q x) + num (fun x => P x ∧ ¬ Q x) = num P := by
  let := Fintype.ofFinite X
  rw [← sum_flag,← sum_flag,← sum_flag,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : Q x <;> simp [h,flag]

theorem num_all [Finite X] (P : X → Prop) :
    num P + num (fun x => ¬ P x) = Nat.card X := by
  let := Fintype.ofFinite X
  rw [← sum_flag,← sum_flag,← Finset.sum_add_distrib]
  have h (x : X) : flag (P x) + flag (¬ P x) = 1 := by by_cases u : P x <;> simp [flag,u]
  simp [h,Nat.card_eq_fintype_card]

theorem num_both [Finite X] [Finite Y] (P : X → Prop) (Q : Y → Prop) :
    num (fun z : X × Y => P z.1 ∧ Q z.2) = num P * num Q := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← sum_flag,← sum_flag,← sum_flag,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases u : P x <;> simp [flag,u]

theorem num_union [Finite X] [Finite Y] (P : X → Y → Prop) {b : ℕ}
    (h : ∀ x, num (P x) ≤ b) : num (fun y => ∃ x, P x y) ≤ Nat.card X * b := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← sum_flag]
  calc
    _ ≤ ∑ y, ∑ x, flag (P x y) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases he : ∃ x, P x y
      · simp only [flag,he,↓reduceIte]
        obtain ⟨x,hx⟩ := he
        exact le_trans (by simp [flag,hx] : 1 ≤ flag (P x y))
          (Finset.single_le_sum (f := fun z => flag (P z y)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
      simp [flag,he]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa [sum_flag,Nat.card_eq_fintype_card] using
        (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x))

end WordTests.Pencil
