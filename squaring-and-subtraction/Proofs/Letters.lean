module

public import Proofs.Dichotomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Expansion of the seven terms of R_L from Section 5, indexed by words. -/
@[expose] public section
namespace AMC
open Filter Set Topology Polynomial Finset

def expL (L : ℕ) (i : Fin 7) : ℕ :=
  if i.val ≤ 2 then i.val else if i.val = 3 then L else 2*L-(6-i.val)

def costL (i : Fin 7) : ℕ := if i.val = 0 ∨ i.val = 3 ∨ i.val = 6 then 0 else 1

def factor (A : ℕ) (i : Fin 7) : ℤ :=
  if i.val = 3 then -1 else (A:ℤ)^costL i

noncomputable def polyL (L A : ℕ) : ℤ[X] := ∑ i : Fin 7, monomial (expL L i) (factor A i)

def orderL {k : ℕ} (L : ℕ) (w : Fin k → Fin 7) : ℕ := ∑ i, expL L (w i)
def costWord {k : ℕ} (w : Fin k → Fin 7) : ℕ := ∑ i, costL (w i)
def term {k : ℕ} (L A n : ℕ) (w : Fin k → Fin 7) : ℤ :=
  if orderL L w = n then ∏ i, factor A (w i) else 0

variable {L A j k n : ℕ}

theorem polyL_monic (hL : 4 ≤ L) (A : ℕ) :
    (polyL L A).Monic ∧ (polyL L A).natDegree = 2*L := by
  have hb : (polyL L A).natDegree ≤ 2*L := by
    refine natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => ?_)
    rw [polyL,finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => coeff_monomial_of_ne _ ?_
    unfold expL
    split_ifs <;> omega
  have h : (polyL L A).coeff (2*L) = 1 := by
    rw [polyL,finsetSum_coeff,Fintype.sum_eq_single (6 : Fin 7)]
    · rw [show expL L 6 = 2*L by simp [expL],coeff_monomial_same]
      simp [factor,costL]
    intro i hi
    apply coeff_monomial_of_ne
    have := show i.val ≠ 6 from fun h => hi (Fin.ext h)
    unfold expL
    split_ifs <;> omega
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hb h,
    natDegree_eq_of_le_of_coeff_ne_zero hb (by rw [h]; decide)⟩

theorem polyL_coeff (L A k n : ℕ) :
    ((polyL L A)^k).coeff n = ∑ w : Fin k → Fin 7, term L A n w := by
  have aux (w : Fin k → Fin 7) (S : Finset (Fin k)) :
      (∏ i ∈ S, monomial (expL L (w i)) (factor A (w i))) =
      monomial (∑ i ∈ S, expL L (w i)) (∏ i ∈ S, factor A (w i)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,monomial_mul_monomial]
  have e : (polyL L A)^k =
      ∏ _i : Fin k, ∑ j : Fin 7, monomial (expL L j) (factor A j) := by
    simp [polyL]
  rw [e,Fintype.prod_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [aux,coeff_monomial]
  rfl

theorem factor_norm (A : ℕ) (i : Fin 7) : |factor A i| = (A:ℤ)^costL i := by
  unfold factor
  split
  · rename_i h; simp [costL,h]
  exact abs_of_nonneg (by positivity)

theorem term_eq {w : Fin k → Fin 7} (he : orderL L w = n) (hw : ∀ i, (w i).val ≠ 3) :
    term L A n w = (A:ℤ)^costWord w := by
  rw [term,ite_eq_left he,costWord,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [factor,ite_eq_right (hw i)]

theorem negative_middle (hL : 4 ≤ L) (hj : 0 < j) (h : 2*j < L) (A : ℕ) :
    ¬PositiveCoeffs ((polyL L A)^j) := by
  have away (w : Fin j → Fin 7) (hw : orderL L w = L) : term L A L w = -1 := by
    have ex : ∃ i, 3 ≤ (w i).val := by
      by_contra! hno
      have hb : orderL L w ≤ ∑ _i : Fin j, 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hno i
        rw [expL,ite_eq_left (by omega)]
        omega
      simp at hb
      omega
    obtain ⟨i,hi⟩ := ex
    have hb : expL L (w i) ≤ L := (Finset.single_le_sum (f:=fun i => expL L (w i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw.le
    have hi' : (w i).val = 3 := by unfold expL at hb; split_ifs at hb <;> omega
    rw [term,ite_eq_left hw,Fintype.prod_eq_single i]
    · simp [factor,hi']
    intro l hl
    have le : expL L (w i) + expL L (w l) ≤ L := by
      have sub : ({i,l} : Finset (Fin j)) ⊆ univ := subset_univ _
      have le := sum_le_sum_of_subset_of_nonneg sub
        (f:=fun i => expL L (w i)) (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair hl.symm] at le
      exact le.trans hw.le
    have hz : (w l).val = 0 := by unfold expL at le; split_ifs at le <;> omega
    simp [factor,costL,hz]
  have hneg : ((polyL L A)^j).coeff L < 0 := by
    rw [polyL_coeff]
    refine Finset.sum_neg' (fun w _ => ?_) ?_
    · by_cases hw : orderL L w = L
      · rw [away w hw]; decide
      simp [term, hw]
    let w : Fin j → Fin 7 := fun i => if i = ⟨0,hj⟩ then 3 else 0
    refine ⟨w,mem_univ _,?_⟩
    have he : orderL L w = L := by
      rw [orderL,Fintype.sum_eq_single (⟨0,hj⟩ : Fin j)]
      · simp [w,expL]
      intro i hi
      simp [w,hi,expL]
    rw [away w he]
    decide
  exact fun hp => hneg.not_ge (hp L)

end AMC
