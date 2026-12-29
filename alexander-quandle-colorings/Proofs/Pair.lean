module
public import Proofs.Defs
@[expose] public section
noncomputable section
namespace Alexander
open Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

theorem evalD (r : A →+ A) (χ : AddChar A ℂ) (a : A) :
    dual r χ a = χ (a - r a) := rfl

theorem mat_eq (r : A →+ A) (V : Matrix I I ℤ) (x : I → A) (i : I) :
    mat r V x i = ∑ j, (V i j • (x j - r (x j)) + V j i • r (x j)) := by
  change dot (V i) x - r (dot ((V - V.transpose) i) x) = _
  simp only [dot, Matrix.sub_apply, Matrix.transpose_apply, map_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [sub_smul, map_sub, map_zsmul, map_zsmul, smul_sub]; abel

theorem evalSum (χ : AddChar A ℂ) (v : I → A) :
    χ (∑ i, v i) = ∏ i, χ (v i) := by
  classical
  generalize (univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h, prod_insert h, AddChar.map_add_eq_mul, ih]

theorem pairing (r : A →+ A) (V : Matrix I I ℤ) (x : I → A) (y : I → AddChar A ℂ) :
    ∏ i, y i (mat r V x i) = ∏ j, (mat (dual r) V y j) (x j) := by
  simp only [mat_eq, evalSum, AddChar.sum_apply]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  have h : (y i - dual r (y i)) (x j) = y i (r (x j)) := by
    have e : y i = (dual r (y i)) + (y i - dual r (y i)) := by abel
    have d := congrArg (fun c : AddChar A ℂ => c (x j)) e
    simp only [AddChar.add_apply, evalD] at d
    apply mul_left_cancel₀ (show y i (x j - r (x j)) ≠ 0 from by
      intro hz
      have hh := (y i).map_add_eq_mul (x j - r (x j)) (-(x j - r (x j)))
      simp [hz] at hh)
    rw [← d, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [AddChar.map_add_eq_mul, AddChar.add_apply, AddChar.zsmul_apply, AddChar.zsmul_apply,
    AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow, h, evalD, mul_comm]

variable [Fintype A]
open scoped Classical
theorem orthL (x : I → A) :
    (∑ y : I → AddChar A ℂ, ∏ i, y i (x i)) =
    if x = 0 then (Fintype.card A : ℂ)^Fintype.card I else 0 := by
  rw [← Fintype.prod_sum (fun i (c : AddChar A ℂ) => c (x i))]
  simp only [AddChar.sum_apply_eq_ite]
  split
  · subst x; simp
  · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem orthR (y : I → AddChar A ℂ) :
    (∑ x : I → A, ∏ i, y i (x i)) =
    if y = 0 then (Fintype.card A : ℂ)^Fintype.card I else 0 := by
  rw [← Fintype.prod_sum (fun i (a : A) => y i a)]
  simp only [AddChar.sum_eq_ite]
  split
  · subst y; simp
  · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem kernelTranspose (f : (I → A) → (I → A)) (g : (I → AddChar A ℂ) → (I → AddChar A ℂ))
    (h : ∀ (x : I → A) (y : I → AddChar A ℂ), ∏ i, y i (f x i) = ∏ j, (g y j) (x j)) :
    Nat.card {x // f x = 0} = Nat.card {y // g y = 0} := by
  have e : (∑ x : I → A, ∑ y : I → AddChar A ℂ, ∏ i, y i (f x i)) =
      ∑ y : I → AddChar A ℂ, ∑ x : I → A, ∏ j, g y j (x j) := by
    simp_rw [h]; rw [sum_comm]
  simp_rw [orthL, orthR, ← sum_filter, sum_const, nsmul_eq_mul] at e
  have d := mul_right_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') : (Fintype.card A : ℂ)^Fintype.card I ≠ 0) e
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  exact_mod_cast d
end Alexander
