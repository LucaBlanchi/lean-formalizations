module
public import Proofs.Pencil.Bonferroni
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

open Finset

theorem uniform [Finite V] [Finite W] (f : V →ₗ[K] W) (hf : Function.Surjective f)
    (P : W → Prop) :
    Nat.card W * num (fun x => P (f x)) = Nat.card V * num P := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  have he (y : W) : ∑ x, flag (P (f x + y)) = num (fun v => P (f v)) := by
    obtain ⟨z,rfl⟩ := hf y
    rw [sum_flag]
    simp_rw [← map_add]
    exact num_comp (Equiv.addRight z) (fun v => P (f v))
  have hg (x : V) : ∑ y, flag (P (f x + y)) = num P := by
    rw [sum_flag]; exact num_comp (Equiv.addLeft (f x)) P
  simpa only [he,hg,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using
    sum_comm (s := univ) (t := univ) (f := fun y x => flag (P (f x + y)))

theorem projective_union {X : Type} [Finite K] [Finite V] [Finite X]
    (P : V → X → Prop) (scale : ∀ v x, P v x → ∀ t : Kˣ, P (t.val • v) x)
    (nz : ∀ v x, P v x → v ≠ 0)
    {c : ℕ} (card : ∀ v, Nat.card V * num (P v) ≤ c * Nat.card X) :
    (Nat.card K - 1) * num (fun x => ∃ v, P v x) ≤ c * Nat.card X := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite X
  have hp (x : X) : (Nat.card K - 1) * flag (∃ v, P v x) ≤ ∑ v, flag (P v x) := by
    by_cases h : ∃ v, P v x
    · simp only [flag,h,↓reduceIte,mul_one]
      obtain ⟨v,hv⟩ := h
      rw [← Nat.card_units,show (∑ w, if P w x then 1 else 0) = num (fun w => P w x)
        from sum_flag _]
      exact Nat.card_le_card_of_injective (fun t : Kˣ => (⟨t.val • v,scale v x hv t⟩ : {w // P w x}))
        (fun a b e => Units.ext (smul_left_injective K (nz v x hv) (congrArg Subtype.val e)))
    simp [flag,h]
  have hu := Finset.sum_le_sum (s := univ) (fun x _ => hp x)
  rw [← Finset.mul_sum,sum_flag,sum_comm] at hu
  simp_rw [sum_flag] at hu
  refine hu.trans ?_
  apply (Nat.mul_le_mul_left_iff (Nat.card_pos (α := V))).mp
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := univ) (fun v _ => card v)

end WordTests.Pencil
