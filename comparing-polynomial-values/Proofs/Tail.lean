module

public import Proofs.Digits

@[expose] public noncomputable section

open Finset Polynomial
namespace PolyPowers

abbrev Cell (m : ℕ) := Fin (2*m+1)

def price {m : ℕ} (d : Cell m) : ℕ := if m ≤ d.val ∧ d.val < 2*m then d.val else 0

def cost (m : ℕ) (Q : ℤ[X]) (H : ℤ) (i : Cell m) :=
  if m ≤ i.val ∧ i.val < 2*m then H ^ i.val else if i.val = 2*m then 1 else Q.coeff i.val

def fill (m : ℕ) (Q : ℤ[X]) (H : ℤ) := block (fun i : Cell m => i.val) (cost m Q H)

variable {m a l : ℕ} {Q : ℤ[X]} {H C : ℤ}

lemma fill_low (Q : ℤ[X]) (H : ℤ) (lt : l < m) : (fill m Q H).coeff l = Q.coeff l := by
  let i : Cell m := ⟨l,by omega⟩
  have hh := block_coeff (index := fun i : Cell m => i.val) (fun _ _ h => Fin.ext h)
    (cost m Q H) i
  apply hh.trans
  unfold cost; simp only [i]; split_ifs <;> first | rfl | omega

lemma fill_pow_low (Q : ℤ[X]) (H : ℤ) (a : ℕ) (lt : l < m) :
    (fill m Q H ^ a).coeff l = (Q^a).coeff l := by
  have hd : X^m ∣ fill m Q H - Q := by
    apply X_pow_dvd_iff.mpr
    intro b hb
    rw [coeff_sub,fill_low _ _ hb,sub_self]
  have e := X_pow_dvd_iff.mp (hd.trans (sub_dvd_pow_sub_pow (fill m Q H) Q a)) l lt
  exact sub_eq_zero.mp ((coeff_sub ..).symm.trans e)

lemma fill_coeff (m a l : ℕ) (Q : ℤ[X]) (H : ℤ) :
    (fill m Q H ^ a).coeff l = ∑ x : Fin a → Cell m,
      if l = ∑ i, (x i).val then ∏ i, cost m Q H (x i) else 0 := by
  have p := block_form (fun (_ : Fin a) (z : Cell m) => z.val) (cost m Q H)
  simp only [prod_const,card_univ,Fintype.card_fin] at p
  rw [fill,p,block,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

lemma reach {m a l : ℕ} (hm : 1 ≤ m) (h : l = 0 ∨ m ≤ l) (e : l ≤ a*(2*m-1)) :
    ∃ x : Fin a → Cell m, (∑ i, (x i).val) = l ∧
      ∀ i, (x i).val = 0 ∨ m ≤ (x i).val ∧ (x i).val < 2*m := by
  induction a generalizing l with
  | zero =>
    have : l = 0 := by simpa using e
    exact ⟨Fin.elim0,by simp [this],fun i => i.elim0⟩
  | succ a ih =>
    rw [Nat.succ_mul] at e
    obtain ⟨d,r,h1,h2,h3,h4,h5⟩ :
        ∃ d r : ℕ, d + r = l ∧ (d = 0 ∨ m ≤ d ∧ d < 2*m) ∧ (r = 0 ∨ m ≤ r) ∧
          d ≤ 2*m ∧ r ≤ a*(2*m-1) := by
      by_cases t : l ≤ 2*m-1
      · exact ⟨l,0,by omega⟩
      have z : 1 ≤ a := by
        by_contra! h
        rw [show a = 0 by omega, zero_mul] at e
        omega
      have := Nat.mul_le_mul_right (2*m-1) z
      by_cases u : l ≤ 3*m-1
      · exact ⟨l-m,m,by omega⟩
      exact ⟨2*m-1,l-(2*m-1),by omega⟩
    obtain ⟨x,g,v⟩ := ih h3 h5
    refine ⟨Fin.cons (⟨d,by omega⟩ : Cell m) x,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,g,h1]
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa only [Fin.cons_zero] using h2
    exact fun j => by simpa only [Fin.cons_succ] using v j

lemma cost_eq (unit : Q.coeff 0 = 1) (H : ℤ) (i : Cell m) (h : i.val = 0 ∨ m ≤ i.val ∧ i.val < 2*m) :
    cost m Q H i = H ^ i.val := by
  unfold cost
  split
  · rfl
  split
  · rw [show i.val = 0 by omega,pow_zero]
  rw [show i.val = 0 by omega,unit,pow_zero]

lemma cost_bound (pos : 0 < H) (h : 1 ≤ C) (le : ∀ i < m, |Q.coeff i| ≤ C) (i : Cell m) :
    |cost m Q H i| ≤ C * H ^ price i := by
  unfold cost price
  split
  · rw [abs_of_pos (pow_pos pos _)]
    exact le_mul_of_one_le_left (pow_pos pos _).le h
  rw [pow_zero,mul_one]
  split
  · simpa using h
  exact le _ (by omega)

lemma term_lower (unit : Q.coeff 0 = 1) (pos : 0 < H) (h : 1 ≤ C)
    (le : ∀ i < m, |Q.coeff i| ≤ C) (x : Fin a → Cell m) (l : ℕ) :
    -(C^a * H^(l-1)) ≤
      if l = ∑ i, (x i).val then ∏ i, cost m Q H (x i) else 0 := by
  have cp : 0 < C := by omega
  have e : -(C^a * H^(l-1)) ≤ 0 := neg_nonpos.mpr (by positivity)
  split
  · rename_i eq
    by_cases v : ∀ i, (x i).val = 0 ∨ m ≤ (x i).val ∧ (x i).val < 2*m
    · exact e.trans (prod_nonneg fun i _ => by rw [cost_eq unit H _ (v i)]; positivity)
    push Not at v
    obtain ⟨j,hj,hj'⟩ := v
    have low : (∑ i, price (x i)) < l := by
      rw [eq]
      apply sum_lt_sum
      · intro i _; unfold price; split <;> omega
      exact ⟨j,mem_univ _,by unfold price; split <;> omega⟩
    apply (abs_le.mp ?_).1
    rw [Finset.abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => cost_bound pos h le (x i))).trans ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (by omega)) (by positivity)
  exact e

end PolyPowers
