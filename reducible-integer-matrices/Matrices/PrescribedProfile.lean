module

public import Matrices.PrescribedModel
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

namespace Matrices.Prescribed
open Finset
noncomputable section

variable {n r : ℕ}

def profiles (n r : ℕ) : Finset (Columns n r) :=
  univ.image (fun w : Fin r → Fin n → Fin (n+1) => fun i j => (w i j).val)

theorem profiles_card (hr : r ≤ n) : (profiles n r).card ≤ (n + 1)^(n*n) := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left n hr)

theorem Factors.profile_mem (F : Factors n r) {A : Mat n} (ha : A.charpoly = F.poly) :
    F.profile A ∈ profiles n r := by
  have hb (i : Fin r) (j : Fin n) : F.profile A i j ≤ n := by
    have h := single_le_sum (f := F.profile A i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact h.trans ((F.profile_sum ha i).le.trans (F.size_bounds.2 i))
  exact mem_image.mpr ⟨fun i j => ⟨_,Nat.lt_succ_iff.mpr (hb i j)⟩,mem_univ _,rfl⟩

theorem count_eq_sum (F : Factors n r) (T : ℝ) :
    count n F.poly T = ∑ w ∈ profiles n r,typeCount F w T := by
  classical
  have hs := sum_fiberwise_of_maps_to
    (s := family .box T (fun A : Mat n => A.charpoly = F.poly))
    (t := profiles n r) (g := F.profile)
    (fun _ h => F.profile_mem (mem_family.mp h).2) (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hs
  rw [count,← hs]
  apply sum_congr rfl
  intro w _
  unfold typeCount
  congr 1
  ext A
  simp [and_assoc]

theorem Factors.weight (F : Factors n r) {A : Mat n} (ha : A.charpoly = F.poly) :
    ∑ i,∑ j,(F.p i).natDegree * F.profile A i j = n := by
  simp only [← mul_sum,F.profile_sum ha,F.degree]

theorem Factors.exponent_le (F : Factors n r) {A : Mat n} (ha : A.charpoly = F.poly) :
    2 * exponent F (F.profile A) ≤ n * (n-1) := by
  have hl : n ≤ centralizerDegree F (F.profile A) := by
    refine (F.weight ha).ge.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  rw [exponent,Nat.mul_sub,Nat.mul_one,← sq]
  omega

/-- The diagonal orbital exponents and the off-diagonal dimension add up exactly. -/
theorem Factors.exponent_formula (F : Factors n r) {A : Mat n} (ha : A.charpoly = F.poly) :
    let w := F.profile A
    let d := fun i j => (F.p i).natDegree * w i j
    let off := (∑ i, crossDegree (d i)) + crossDegree (fun i => ∑ j,d i j)
    let orb := ∑ i,∑ j,((F.p i).natDegree * ((F.p i).natDegree - 1) / 2) * w i j ^ 2
    2 * (off + orb) + centralizerDegree F w = n^2 ∧ exponent F w = off + orb := by
  intro w d off orb
  have h (k a : ℕ) : (k*a)^2 = 2 * (k*(k-1)/2 * a^2) + k*a^2 := by
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd,
      ← add_mul,mul_pow]
    have he : k*(k-1)+k=k^2 := by
      rw [Nat.mul_sub,mul_one,sq]
      have := Nat.le_mul_self k
      omega
    rw [he]
  have hw : (∑ i,∑ j,d i j) = n := F.weight ha
  have he : 2 * (off + orb) + centralizerDegree F w = n^2 := by
    have hs := sum_sq_add_two_crossDegree (fun i => ∑ j,d i j)
    rw [hw] at hs
    simp only [← sum_sq_add_two_crossDegree (d _),sum_add_distrib,← mul_sum] at hs
    have hm : (∑ i,∑ j,(d i j)^2) = 2*orb + centralizerDegree F w := by
      simp only [d,h,sum_add_distrib,← mul_sum,orb,centralizerDegree]
    rw [hm] at hs
    unfold off
    omega
  exact ⟨he,by unfold exponent; omega⟩

end
end Matrices.Prescribed
