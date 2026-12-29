module

public import Proofs.Mask
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Polynomial
namespace PolyPowers

variable {L n i : ℕ} {R F : ℤ[X]}

def layer (R F : ℤ[X]) (L : ℕ) := R*(1 + X^L * F)

lemma square_term (k : ℕ) :
    ∃ B : ℤ[X], (1 + X^L * F)^k = 1 + C (k : ℤ) * X^L * F + X^(2*L) * B := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨C (k : ℤ) * F^2 + B * (1 + X^L * F),?_⟩
    rw [pow_succ,h,two_mul,pow_add]
    rw [Nat.cast_succ,map_add,map_one]; ring

lemma layer_formula (hi : i < 2*L) :
    (layer R F L ^ n).coeff i =
      (R^n).coeff i + n * (if L ≤ i then (R^n*F).coeff (i-L) else 0) := by
  obtain ⟨B,e⟩ := square_term (F := F) (L := L) n
  have eq : layer R F L ^ n = R^n + C (n : ℤ) * (X^L * (R^n * F)) +
      X^(2*L) * (R^n * B) := by rw [layer,mul_pow,e]; ring
  rw [eq,coeff_add,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hi),add_zero]

lemma layer_low (R F : ℤ[X]) (n : ℕ) (e : i < L) :
    (layer R F L ^ n).coeff i = (R^n).coeff i := by
  rw [layer_formula (by omega),ite_eq_right (not_le.mpr e),mul_zero,add_zero]

lemma layer_bad (n0 : 0 < n) (low : (R^n).natDegree < L) (e : i < L)
    (test : (R^n*F).coeff i < 0) : (layer R F L ^ n).coeff (i+L) < 0 := by
  rw [layer_formula (by omega),coeff_eq_zero_of_natDegree_lt (low.trans_le (by omega)),
    ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel,zero_add]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast n0) test

lemma layer_good (p : Pos (R^n)) (u : Pos (R^n*F)) (hi : i < 2*L) :
    0 ≤ (layer R F L ^ n).coeff i := by
  rw [layer_formula hi]
  refine add_nonneg (p _) (mul_nonneg (by positivity) ?_)
  split
  · exact u _
  exact le_rfl

/-- A witness for the next missing exponent, keeping the earlier
failures. Only a finite initial segment is prescribed. -/
lemma next_layer (p : ℤ[X]) (h : p.coeff 0 = 1) (lin : 0 < p.coeff 1)
    (b : ℕ) (b0 : 0 < b) (pb : Pos (p^b))
    (A : Finset ℕ) (pa : ∀ a ∈ A, Pos (p^a))
    (diff : ∀ a ∈ A, a ≠ b) (bad : ∀ a ∈ A, a < b → ¬Pos (p^(b-a))) :
    ∃ (V : ℤ[X]) (m : ℕ), V.coeff 0 = 1 ∧ 0 < V.coeff 1 ∧ 1 < m ∧ A.sup id ≤ m ∧
      (∀ a ∈ A, ∀ i < m, 0 ≤ (V^a).coeff i) ∧ (∃ i < m, (V^b).coeff i < 0) ∧
      ∀ a < b, ¬Pos (p^a) → ∃ i < m, (V^a).coeff i < 0 := by
  let D := (b + A.sup id + 2)*p.natDegree + 2
  have d2 : 1 < D := by unfold D; omega
  have low (j : ℕ) (e : j ≤ b + A.sup id + 2) : (p^j).natDegree < D := by
    rw [natDegree_pow]
    unfold D
    exact (Nat.mul_le_mul_right _ e).trans_lt (by omega)
  have da (a : A) := low a.val (by
    have e : a.val ≤ A.sup id := Finset.le_sup (f := id) a.property
    omega)
  have db := low b (by omega)
  let w (a : A) := wt D (p^a.val)
  have sep := fun a : A => centred h lin (diff _ a.property) (bad _ a.property)
    (pa _ a.property) pb (da a) db
  obtain ⟨k,F,hk,cut,g,z⟩ := amplified (w := w) (u := wt D (p^b))
    (fun i => pb i.val) (mass pb (unit_pow h _) (by omega))
    (fun j i => pa _ j.property i.val) sep
  let R := tensor k (radix D) p
  let U := panel D F
  let c := code (radix D) (centre k D)
  let L := D + c + (R^b).natDegree + A.sup id + 1
  have lr : 0 < radix D := by unfold radix; omega
  have dr : D ≤ radix D := by unfold radix; omega
  have ld : D < L := by unfold L; omega
  have eq {i : ℕ} (a : ℕ) (hi : i < D) (na : (p^a).natDegree < D) :
      (layer R U L ^ a).coeff i = (p^a).coeff i :=
    (layer_low _ _ a (hi.trans ld)).trans (tensor_read a na lr dr hk h i hi)
  have one (i : ℕ) (hi : i < D) : (layer R U L).coeff i = p.coeff i := by
    simpa using eq (i := i) 1 hi (low _ (by omega))
  refine ⟨layer R U L,2*L,(one 0 (by omega)).trans h,(one 1 d2).symm ▸ lin,by omega,by unfold L; omega,?_,?_,?_⟩
  · intro a ha i hi
    apply layer_good (tensor_pos a (da ⟨a,ha⟩) (pa a ha)) _ hi
    rw [tensor_pow _ _ (da ⟨a,ha⟩)]
    exact pass (w := w ⟨a,ha⟩) (fun u => pa a ha _) cut (z ⟨a,ha⟩)
  · have lc : c < L := by unfold L; omega
    refine ⟨c+L,by omega,layer_bad b0 (by unfold L; omega) lc ?_⟩
    unfold R
    rw [tensor_pow _ _ db]
    exact fail (by omega) g
  intro a ha fail'
  unfold Pos at fail'
  push Not at fail'
  obtain ⟨i,hi⟩ := fail'
  have na := low a (by omega)
  have lt : i < D := by
    by_contra e
    rw [coeff_eq_zero_of_natDegree_lt (na.trans_le (not_lt.mp e))] at hi
    omega
  exact ⟨i,by omega,by rw [eq a lt na]; exact hi⟩

end PolyPowers
