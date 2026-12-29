module

public import Proofs.Complete
public import Proofs.Layer
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public noncomputable section

open Polynomial Finset
namespace PolyPowers

def Numerical (S : Set ℕ) := 0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧
  ∃ c : ℕ, 0 < c ∧ ∀ k, c ≤ k → k ∈ S

lemma gaps {S : Set ℕ} (num : Numerical S) (A : Finset ℕ) (g : ∀ a ∈ A, 0 < a ∧ a ∈ S) (n : ℕ) :
    ∃ p : ℤ[X], p.Monic ∧ p.coeff 0 = 1 ∧ 0 < p.coeff 1 ∧ (∀ a ∈ A, Pos (p^a)) ∧
    ∀ b < n, b ∉ S → ¬Pos (p^b) := by
  induction n with
  | zero =>
    have hp : Pos (X+1) := by
      intro i
      rw [coeff_add,coeff_X,coeff_one]
      split <;> split <;> norm_num
    exact ⟨X+1,by simpa using monic_X_add_C (1:ℤ),by simp,by simp [coeff_one],
      fun _ _ => hp.pow _,fun b h => False.elim (by omega)⟩
  | succ b ih =>
    obtain ⟨p,hp,h,lin,pa,old⟩ := ih
    by_cases excluded : b ∉ S ∧ Pos (p^b)
    · obtain ⟨out,pb⟩ := excluded
      have b0 : 0 < b := Nat.pos_of_ne_zero (fun e => out (e.symm ▸ num.1))
      have sep (a : ℕ) (ha : a ∈ A) : a ≠ b := fun e => out (e ▸ (g a ha).2)
      have bad (a : ℕ) (ha : a ∈ A) (lt : a < b) : ¬Pos (p^(b-a)) := by
        have := (g a ha).1
        apply old _ (by omega)
        intro hab
        apply out
        simpa [Nat.add_sub_of_le lt.le] using num.2.1 _ (g _ ha).2 _ hab
      obtain ⟨V,m,u,l,m1,ma,good,fail,keep⟩ := next_layer p h lin b b0 pb A pa sep bad
      obtain ⟨W,hw,gw,e⟩ := complete u m1 A ma good
      have eq (i : ℕ) (hi : i < m) : W.coeff i = V.coeff i := by simpa using e 1 i hi
      refine ⟨W,hw,(eq 0 (by omega)).trans u,by rw [eq 1 m1]; exact l,gw,?_⟩
      intro i hi gap wi
      have : ∃ k < m, (V^i).coeff k < 0 := by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
        · exact fail
        exact keep i lt (old i lt gap)
      obtain ⟨k,hk,hv⟩ := this
      exact (not_lt.mpr (wi k)) ((e i k hk).symm ▸ hv)
    refine ⟨p,hp,h,lin,pa,?_⟩
    intro i hi gap wi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · exact excluded ⟨gap,wi⟩
    exact old i lt gap wi

lemma monic_semigroup {S : Set ℕ} (num : Numerical S) :
    ∃ p : ℤ[X], p.Monic ∧ p.coeff 0 = 1 ∧ 0 < p.coeff 1 ∧ 0 < p.natDegree ∧ expSet p = S := by
  classical
  obtain ⟨c,hc,full⟩ := num.2.2
  let A := (range (2*c)).filter fun i => 0 < i ∧ i ∈ S
  obtain ⟨p,hp,h,lin,pa,old⟩ := gaps num A (fun _ ha => (mem_filter.mp ha).2) c
  have pos : 0 < p.natDegree := by
    by_contra! e
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 1)] at lin
    omega
  refine ⟨p,hp,h,lin,pos,Set.ext fun i => ⟨?_,?_⟩⟩
  · intro pi
    by_contra gap
    exact old i (lt_of_not_ge (fun e => gap (full i e))) gap pi
  change i ∈ S → Pos (p^i)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases z : i = 0
    · rw [z,pow_zero]
      exact Pos.one
    by_cases small : i < 2*c
    · exact pa i (mem_filter.mpr ⟨mem_range.mpr small,by omega,hi⟩)
    have h1 := ih c (by omega) (full c le_rfl)
    have h2 := ih (i-c) (by omega) (full _ (by omega))
    simpa [←pow_add,Nat.add_sub_of_le (by omega : c ≤ i)] using h1.mul h2

lemma dilated_coeff (p : ℤ[X]) (q : ℤ) (i : ℕ) :
    (p.comp (C q * X)).coeff i = p.coeff i * q^i := by
  have e := p.as_sum_range_C_mul_X_pow' (show p.natDegree < p.natDegree+i+1 by omega)
  conv_lhs => rw [e]
  rw [Polynomial.sum_comp,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,← mul_assoc,← map_mul,
      coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j _ hj
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,←mul_assoc,←map_mul,
      coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]

lemma realize {S : Set ℕ} (num : Numerical S) {q : ℕ} (hq : 0 < q) :
    ∃ W : ℤ[X], W.coeff 0 = 1 ∧ 0 < W.natDegree ∧ 0 < W.leadingCoeff ∧
      (∀ i > 0, (q:ℤ) ∣ W.coeff i) ∧ expSet W = S := by
  obtain ⟨p,hp,h,_,pos,e⟩ := monic_semigroup num
  have q0 : 0 < (q:ℤ) := by exact_mod_cast hq
  have eq := natDegree_C_mul_X _ q0.ne'
  refine ⟨p.comp (C (q:ℤ)*X),by rw [dilated_coeff,h,pow_zero,one_mul],by rw [natDegree_comp,eq,mul_one]; exact pos,
     ?_,?_,?_⟩
  · rw [leadingCoeff_comp (by omega),hp.leadingCoeff,leadingCoeff_mul,
        leadingCoeff_C,leadingCoeff_X]
    positivity
  · intro i hi
    rw [dilated_coeff]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _
  rw [← e]
  ext n
  change Pos ((p.comp (C (q:ℤ)*X))^n) ↔ Pos (p^n)
  simp only [←pow_comp,Pos,dilated_coeff,mul_nonneg_iff_of_pos_right (pow_pos q0 _)]

end PolyPowers
