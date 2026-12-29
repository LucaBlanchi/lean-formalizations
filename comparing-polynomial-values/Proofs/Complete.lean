module

public import Proofs.Tail
public import Proofs.Layer

@[expose] public noncomputable section

open Finset Polynomial
namespace PolyPowers

variable {m a l : ℕ} {Q : ℤ[X]} {H C : ℤ}

lemma fill_monic (Q : ℤ[X]) (m : ℕ) (H : ℤ) : (fill m Q H).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (2*m)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N h
    rw [fill,block,finsetSum_coeff]
    apply sum_eq_zero
    intro x _
    rw [coeff_C_mul_X_pow,ite_eq_right (by have := x.isLt; omega)]
  let i : Cell m := ⟨2*m,by omega⟩
  apply (block_coeff (index := fun i : Cell m => i.val) (fun _ _ h => Fin.ext h)
    (cost m Q H) i).trans
  simp [cost,i]

lemma fill_grow (unit : Q.coeff 0 = 1) (hm : 1 ≤ m)
    (h : 1 ≤ C) (le : ∀ i < m, |Q.coeff i| ≤ C) (pos : 0 < H)
    (Z : ℤ) (hnZ : 0 ≤ Z)
    (large : Fintype.card (Fin a → Cell m) * C^a + Z < H)
    (lo : m ≤ l) (hi : l ≤ a*(2*m-1)) : Z < (fill m Q H ^ a).coeff l := by
  classical
  obtain ⟨u,eq,v⟩ := reach hm (.inr lo) hi
  let T (x : Fin a → Cell m) :=
    if l = ∑ i, (x i).val then ∏ i, cost m Q H (x i) else 0
  let B := C^a * H^(l-1)
  have nn : 0 ≤ B := by unfold B; positivity
  have p : T u = H^l := by
    rw [show T u = _ from ite_eq_left eq.symm,
      prod_congr rfl (fun i _ => cost_eq unit H _ (v i)),prod_pow_eq_pow_sum,eq]
  have low (x : Fin a → Cell m) : (if u = x then H^l else 0) - B ≤ T x := by
    split
    · subst x; rw [p]; exact sub_le_self _ nn
    rw [zero_sub]
    exact term_lower unit pos h le x l
  have sum := sum_le_sum (s := univ) (fun x _ => low x)
  rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ _),sum_const,card_univ,nsmul_eq_mul] at sum
  rw [fill_coeff]
  apply lt_of_lt_of_le _ sum
  rw [show H^l = H * H^(l-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
  unfold B
  rw [← mul_assoc,←sub_mul]
  have lowZ : Z < H-(Fintype.card (Fin a → Cell m) : ℤ)*C^a := by omega
  exact lowZ.trans_le (le_mul_of_one_le_right (by omega) (one_le_pow₀ (by omega)))

lemma fill_middle (unit : Q.coeff 0 = 1) (hm : 1 ≤ m)
    (h : 1 ≤ C) (le : ∀ i < m, |Q.coeff i| ≤ C) (pos : 0 < H)
    (large : Fintype.card (Fin a → Cell m) * C^a < H)
    (lo : m ≤ l) (hi : l ≤ a*(2*m-1)) : 0 < (fill m Q H ^ a).coeff l := by
  exact fill_grow unit hm h le pos 0 le_rfl (by simpa using large) lo hi

lemma fill_high (ha : a ≤ m) (pos : 0 < H) (hi : a*(2*m-1) < l) :
    0 ≤ (fill m Q H ^ a).coeff l := by
  rw [fill_coeff]
  apply sum_nonneg
  intro x _
  split
  · rename_i e
    apply prod_nonneg
    intro i _
    have h : m ≤ (x i).val := by
      have u : ∑ j ∈ univ.erase i, (x j).val ≤ (a-1)*(2*m) := by
        calc
          _ ≤ ∑ _ ∈ univ.erase i, 2*m := sum_le_sum (fun j _ => Nat.le_of_lt_succ (x j).isLt)
          _ = _ := by simp
      rw [← sum_erase_add _ _ (mem_univ i)] at e
      have q : a*(2*m-1) = a*(2*m) - a := by rw [Nat.mul_sub,Nat.mul_one]
      have ap : 0 < a := Nat.zero_lt_of_lt i.isLt
      have r : (a-1)*(2*m) + 2*m = a*(2*m) := by
        rw [← Nat.succ_mul,show (a-1).succ = a by omega]
      omega
    unfold cost
    split_ifs
    · positivity
    · norm_num
    have := (x i).isLt
    omega
  exact le_rfl

/-- Monic completion. A single terminal coefficient equal to one is
allowed because generator exponents are small relative to m. -/
lemma complete (unit : Q.coeff 0 = 1) (hm : 1 < m) (A : Finset ℕ) (ha : A.sup id ≤ m)
    (good : ∀ a ∈ A, ∀ i < m, 0 ≤ (Q^a).coeff i) :
    ∃ V : ℤ[X], V.Monic ∧ (∀ a ∈ A, Pos (V^a)) ∧ ∀ j i, i < m → (V^j).coeff i = (Q^j).coeff i := by
  let M := 1 + ∑ i ∈ range m, |Q.coeff i|
  have h : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have le (i : ℕ) (hi : i < m) : |Q.coeff i| ≤ M := by
    have := single_le_sum (f := fun i => |Q.coeff i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)
    unfold M; omega
  let U (a : ℕ) : ℤ := Fintype.card (Fin a → Cell m) * M^a
  let H : ℤ := (A.sup (fun a => (U a).toNat) : ℕ) + (1:ℤ)
  have pos : 0 < H := by unfold H; positivity
  refine ⟨fill m Q H,fill_monic Q m H,?_,fun j _ hi => fill_pow_low Q H j hi⟩
  intro a e l
  by_cases lo : l < m
  · rw [fill_pow_low _ _ _ lo]
    exact good _ e _ lo
  by_cases hi : l ≤ a*(2*m-1)
  · have u : U a < H := by
      have v : (U a).toNat ≤ A.sup (fun a => (U a).toNat) := le_sup (f := fun a => (U a).toNat) e
      unfold H; omega
    exact (fill_middle unit hm.le h le pos u (by omega) hi).le
  exact fill_high ((le_sup (f := id) e).trans ha) pos (not_le.mp hi)

end PolyPowers
