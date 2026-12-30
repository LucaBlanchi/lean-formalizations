module

public import Proofs.Factors
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public noncomputable section

namespace TwoProfiles.Tests
open Finset Classical

/-- An elementary integral dependence, by counting points of large boxes. -/
theorem collision {κ I : Type} [Fintype κ] [Fintype I] (v : I → κ → ℕ)
    (h : Fintype.card I = Fintype.card κ + 1) :
    ∃ a b : I → ℕ, a ≠ b ∧ ∀ k, ∑ i, a i * v i k = ∑ i, b i * v i k := by
  let M := univ.sup (fun k => ∑ i, v i k) + 1
  let d := Fintype.card κ
  let N := M^d + 1
  have hn : 0 < N := Nat.succ_pos _
  have small (a : I → Fin N) (k) : ∑ i, (a i).val * v i k < N*M := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun i => N * v i k)
      (fun i _ => Nat.mul_le_mul_right _ (a i).isLt.le)) ?_
    rw [← mul_sum]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le (le_sup (f := fun k => ∑ i, v i k) (mem_univ k))) hn
  let t (a : I → Fin N) (k : κ) : Fin (N*M) := ⟨_,small a k⟩
  have ht : Fintype.card (κ → Fin (N*M)) < Fintype.card (I → Fin N) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,h,pow_succ,mul_pow]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos hn)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt t ht
  exact ⟨fun i => (x i).val,fun i => (y i).val,
    fun h => hne (funext fun i => Fin.ext (congrFun h i)),
    fun k => congrArg Fin.val (congrFun he k)⟩

theorem separate {κ I : Type} [Fintype κ] [Fintype I] (v : I → κ → ℕ)
    (h : Fintype.card I = Fintype.card κ + 1)
    (w : I → ℕ) (hw : Function.Injective w) :
    ∃ (a b : I → ℕ) (i : I), 0 < a i ∧ (∀ j, 0 < b j → w j < w i) ∧
      ∀ k, ∑ j, a j * v j k = ∑ j, b j * v j k := by
  obtain ⟨x,y,hne,he⟩ := collision v h
  let s := univ.filter (fun i => x i ≠ y i)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image s w hs
  have hs' (j : I) (hj : x j ≠ y j) (hji : j ≠ i) : w j < w i :=
    lt_of_le_of_ne (hmax _ (mem_filter.mpr ⟨mem_univ _,hj⟩)) (fun e => hji (hw e))
  let a (j) := x j - y j
  let b (j) := y j - x j
  have eq (k : κ) : ∑ j, a j * v j k = ∑ j, b j * v j k := by
    have e (j) : a j + y j = b j + x j := by unfold a b; omega
    apply Nat.add_right_cancel (m := ∑ j, y j * v j k)
    conv_rhs => rw [← he k]
    simp only [← sum_add_distrib,← add_mul,e]
  rcases lt_or_gt_of_ne (mem_filter.mp hi).2 with e|e
  · refine ⟨b,a,i,Nat.sub_pos_of_lt e,fun j hj => ?_,fun k => (eq k).symm⟩
    unfold a at hj
    exact hs' j (by omega) (by rintro rfl; omega)
  · refine ⟨a,b,i,Nat.sub_pos_of_lt e,fun j hj => ?_,eq⟩
    unfold b at hj
    exact hs' j (by omega) (by rintro rfl; omega)

lemma smooth_product {m : ℕ} (hm : m ≠ 0) {I : Type} [Fintype I] (f : I → ℕ)
    (hs : ∀ i, Smooth m (f i)) (a b : I → ℕ)
    (h : ∀ p : Pr m, ∑ i, a i * (f i).factorization p.val =
      ∑ i, b i * (f i).factorization p.val) :
    ∏ i, f i ^ a i = ∏ i, f i ^ b i := by
  have e (c : I → ℕ) : ∏ i, f i ^ c i =
      ∏ p : Pr m, p.val ^ ∑ i, c i * (f i).factorization p.val := by
    simp only [← Finset.prod_pow_eq_pow_sum]
    rw [prod_comm]
    apply prod_congr rfl
    intro i _
    conv_lhs => rw [(hs i).expand hm,← prod_pow]
    exact prod_congr rfl fun p _ => by rw [← pow_mul,Nat.mul_comm]
  rw [e,e]
  exact prod_congr rfl fun p _ => congrArg (p.val ^ ·) (h p)

end TwoProfiles.Tests
