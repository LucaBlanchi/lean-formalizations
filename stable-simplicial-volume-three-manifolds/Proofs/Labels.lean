module

public import Proofs.Word
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace JSJLocal

open Monoid Equiv Set

variable {A : Type} [Group A]

theorem free_countable [Finite A] : Countable (Free A) := by
  let : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  exact (Coprod.mk_surjective (M := A) (N := Multiplicative ℤ)).countable

def level (g : Free A) : ℤ :=
  (Coprod.lift (1 : A →* Multiplicative ℤ) (MonoidHom.id _) g).toAdd

def start (g : Free A) := shift A (-level g) * g

theorem level_shift (g : Free A) : level (shift A 1 * g) = 1 + level g := by
  simp only [level, shift, map_mul, Coprod.lift_apply_inr, MonoidHom.id_apply]
  rfl

theorem start_shift (g : Free A) : start (shift A 1 * g) = start g := by
  unfold start
  rw [level_shift, ← mul_assoc, ← shift_add, show -(1 + level g) + 1 = -level g by omega]

/-- Label a finite sample by integers so that the t-edges advance by one.
Distinct t-lines receive widely separated offsets. -/
theorem label [Finite A] {S : Set (Free A)} (hs : S.Finite) :
    ∃ ℓ : Free A → ℤ, InjOn ℓ S ∧ ∀ x, ℓ (shift A 1 * x) = 1 + ℓ x := by
  let : Countable (Free A) := free_countable
  obtain ⟨code, hi⟩ := Countable.exists_injective_nat (Free A)
  obtain ⟨b, hb⟩ := (hs.image2 (fun x y => |level x - level y|) hs).bddAbove
  let M := |b| + 1
  have hm : 0 < M := by unfold M; have := abs_nonneg b; omega
  refine ⟨fun x => level x + M * code (start x), ?_, fun x => ?_⟩
  · intro x hx y hy he
    change level x + M * ↑(code (start x)) = level y + M * ↑(code (start y)) at he
    have H : M ∣ level x - level y := by
      refine ⟨(code (start y) : ℤ) - code (start x), ?_⟩
      rw [mul_sub]
      omega
    have hxy : |level x - level y| ≤ b := hb ⟨x, hx, y, hy, rfl⟩
    have hl := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd H (by unfold M; have := le_abs_self b; omega))
    rw [hl] at he
    have hq := hi (Nat.cast_injective (mul_left_cancel₀ hm.ne' (add_left_cancel he)))
    unfold start at hq
    rw [hl] at hq
    exact mul_left_cancel hq
  · simp [level_shift, start_shift, add_assoc]

theorem labels_mod [Finite A] {S : Set (Free A)} (hs : S.Finite) :
    ∃ B : ℕ, ∀ N > B, ∃ ℓ : Free A → ZMod N,
      InjOn ℓ S ∧ ∀ x, ℓ (shift A 1 * x) = 1 + ℓ x := by
  obtain ⟨ℓ, hi, ht⟩ := label hs
  obtain ⟨b, hb⟩ := (hs.image2 (fun x y => |ℓ y - ℓ x|) hs).bddAbove
  refine ⟨b.natAbs, fun N hN => ⟨fun x => (ℓ x : ZMod N), ?_, fun x => by simp [ht]⟩⟩
  intro x hx y hy he
  have hd := ((ZMod.intCast_eq_intCast_iff (ℓ x) (ℓ y) N).mp he).dvd
  have hxy : |ℓ y - ℓ x| ≤ b := hb ⟨x, hx, y, hy, rfl⟩
  exact hi hx hy (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by omega))).symm

end JSJLocal
