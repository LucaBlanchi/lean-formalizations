module

public import Proofs.Letters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A term with largest weight exists at every exponent for a sufficiently high power. -/
@[expose] public section
namespace AMC
open Filter Set Topology Polynomial Finset

variable {L A j k n : ℕ}

theorem first_ones (h : j ≤ k) :
    (∑ i : Fin k, if i.val < j then 1 else 0 : ℕ) = j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then (1:ℕ) else 0) k,
    sum_boole]
  have e : (Finset.range k).filter (· < j) = Finset.range j := by
    ext x; simp; omega
  simp [e]

theorem steps (B k n : ℕ) (hb : B ≤ k) (hn : n ≤ B*k+k) :
    ∃ i ≤ k, ∃ u ≤ k, n = B*i+u := by
  by_cases h : n < B*k
  · have b : 0 < B := by by_contra! h'; rw [Nat.eq_zero_of_le_zero h',zero_mul] at h; omega
    exact ⟨n/B,((Nat.div_lt_iff_lt_mul b).mpr (by rwa [mul_comm])).le,
      n%B,(Nat.mod_lt _ b).le.trans hb,(Nat.div_add_mod _ _).symm⟩
  exact ⟨k,le_rfl,n-B*k,by omega,by omega⟩

theorem word_witness (hL : 4 ≤ L) (hk : 2*L ≤ k) (hn : n ≤ 2*L*k) :
    ∃ w : Fin k → Fin 7, orderL L w = n ∧ (∀ i, (w i).val ≠ 3) ∧
      costWord w = min (min n k) (2*L*k - n) := by
  have large : 2*k ≤ 2*L*k := Nat.mul_le_mul_right _ (by omega)
  by_cases h : n ≤ k
  · let w : Fin k → Fin 7 := fun i => if i.val < n then 1 else 0
    have e (i : Fin k) : expL L (w i) = if i.val < n then 1 else 0 := by
      unfold w; split <;> rfl
    have f (i : Fin k) : costL (w i) = if i.val < n then 1 else 0 := by
      unfold w; split <;> rfl
    refine ⟨w,by simp_rw [orderL,e];exact first_ones h,fun i => ?_,?_⟩
    · unfold w; split <;> decide
    simp_rw [costWord,f,first_ones h]
    omega
  by_cases hs : 2*L*k-n ≤ k
  · let t := 2*L*k-n
    let w : Fin k → Fin 7 := fun i => if i.val < t then 5 else 6
    have e (i : Fin k) : expL L (w i) + (if i.val < t then 1 else 0) = 2*L := by
      unfold w; split <;> simp [expL]; omega
    have f (i : Fin k) : costL (w i) = if i.val < t then 1 else 0 := by
      unfold w; split <;> rfl
    refine ⟨w,?_,fun i => ?_,?_⟩
    · have eq := Finset.sum_congr (s₁:=univ) rfl (fun i _ => e i)
      rw [sum_add_distrib,first_ones hs,sum_const,card_univ,Fintype.card_fin,
        smul_eq_mul,mul_comm k] at eq
      unfold orderL
      omega
    · unfold w; split <;> decide
    simp_rw [costWord,f,first_ones (show t ≤ k from hs)]
    omega
  have hh : n-k ≤ (2*L-3)*k+k := by rw [Nat.sub_mul]; omega
  obtain ⟨i,hi,j,hj,he⟩ := steps (2*L-3) k (n-k) (by omega) hh
  let w : Fin k → Fin 7 := fun l =>
    if l.val < i then (if l.val < j then 5 else 4) else (if l.val < j then 2 else 1)
  have e (l : Fin k) : expL L (w l) =
      1 + (2*L-3)*(if l.val < i then 1 else 0) + (if l.val < j then 1 else 0) := by
    unfold w
    split_ifs <;> simp [expL] <;> omega
  have f (l : Fin k) : costL (w l) = 1 := by unfold w; split_ifs <;> rfl
  refine ⟨w,?_,fun l => ?_,?_⟩
  · simp_rw [orderL,e]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,first_ones hi,first_ones hj,
      sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  · unfold w; split_ifs <;> decide
  simp_rw [costWord,f]
  simp
  omega

theorem negative_cost (hL : 4 ≤ L) {w : Fin k → Fin 7} (he : orderL L w = n)
    (hi : ∃ i, (w i).val = 3) :
    costWord w < min (min n k) (2*L*k - n) := by
  obtain ⟨i,hi⟩ := hi
  have a : costWord w < orderL L w := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · unfold costL expL; split_ifs <;> omega
    simp [costL,expL,hi]; omega
  have b : costWord w < ∑ _j : Fin k, 1 := by
    unfold costWord
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · unfold costL; split_ifs <;> omega
    simp [costL,hi]
  have c : costWord w + orderL L w < ∑ _j : Fin k, 2*L := by
    rw [costWord,orderL,← sum_add_distrib]
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · unfold costL expL; split_ifs <;> omega
    simp [costL,expL,hi]; omega
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm k] at b c
  omega

end AMC
