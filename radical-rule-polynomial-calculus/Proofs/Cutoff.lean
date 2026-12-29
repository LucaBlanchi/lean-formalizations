module
public import Proofs.Substitution

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
open MvPolynomial
variable {M : Type} [DecidableEq M] [Fintype M] {D : ℕ}
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ

variable (p : M → Pair J T K)

theorem proj_base_below (h : ∀ i, Valid D 0 (p i)) (ht : 0 < t) (hd : t ≤ D) :
    Below (D/t) (proj p 1) := by
  intro I hi
  have he : I ≠ ∅ := by
    have := (Nat.le_div_iff_mul_le ht).mpr (show 1*t ≤ D by simpa)
    apply card_pos.mp (this.trans hi) |>.ne_empty
  simp [proj_one p ht h,base,he]

theorem card_weight {i : M} (h : ∀ m, Valid D 0 (p m)) (hi : Valid D (t-1) (p i))
    (s : Finset (M × J × T)) (I : Finset M) (he : moment p s I ≠ 0) :
    t*I.card + (t-1) ≤ s.card := by
  have bound (m : M) : (if m ∈ I then t else 0) + (if m = i then t-1 else 0) ≤ (slice s m).card := by
    have hn : valAt p s I m ≠ 0 := fun eq => he (prod_eq_zero (mem_univ m) eq)
    by_contra! hsmall
    apply hn
    by_cases same : m = i
    · subst m
      by_cases hm : i ∈ I
      · simp only [hm,ite_true] at hsmall
        rw [valAt,ite_eq_left hm]; exact hi.upper _ (by omega)
      · simp only [hm,ite_false,ite_true] at hsmall
        rw [valAt,ite_eq_right hm]; exact hi.lower _ (by omega)
    · simp only [same,ite_false,add_zero] at hsmall
      by_cases hm : m ∈ I
      · rw [valAt,ite_eq_left hm]; exact (h m).upper _ (by simpa [hm] using hsmall)
      · simp [hm] at hsmall
  have l := sum_le_sum (s := univ) (fun m _ => bound m)
  rw [slice_total,sum_add_distrib] at l
  simpa [← sum_filter,mul_comm] using l

theorem proj_below (ht : 0 < t) {i : M} (h : ∀ m, Valid D 0 (p m)) (hi : Valid D (t-1) (p i))
    (P : R) (hd : P.totalDegree < D) : Below (D/t) (proj p P) := by
  intro I hI
  rw [proj_apply,sum_apply]
  apply sum_eq_zero
  intro e he
  suffices h0 : moment p e.support I = 0 by rw [Pi.smul_apply,h0,smul_zero]
  by_contra hn
  have a := (card_weight p h hi e.support I hn).trans ((exp_bound e).trans (le_totalDegree he))
  have b := Nat.mod_add_div D t
  have c := Nat.mod_lt D ht
  have d := Nat.mul_le_mul_left t hI
  omega

end RadicalPC
