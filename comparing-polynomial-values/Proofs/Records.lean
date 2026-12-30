module

public import Proofs.Pump
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Ordered chains and a linear budget for the exceptional steps. -/
@[expose] public noncomputable section
namespace AMC
open Finset

variable {a : ℕ → ℕ} {n i r C : ℕ}

lemma Reaches.ordered (h : Reaches n r) (hn : 1 < n) :
    ∃ a : ℕ → ℕ, Chain a r ∧ a r = n ∧ Monotone a ∧ 2 ≤ a 1 := by
  obtain ⟨b,hb,hr⟩ := h
  let S := (range (r+1)).image b
  have mem (j : ℕ) (hj : j ≤ r) : b j ∈ S := mem_image_of_mem _ (mem_range.mpr (by omega))
  have one : 1 ∈ S := hb.1 ▸ mem 0 (Nat.zero_le _)
  let e := S.orderEmbOfFin rfl
  have enum (x : ℕ) (hx : x ∈ S) : ∃ j, e j = x := by
    change x ∈ Set.range (S.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin];exact hx
  obtain ⟨z,hz⟩ := enum 1 one
  obtain ⟨q,hq⟩ := enum n (hr ▸ mem r le_rfl)
  let idx (j : ℕ) : Fin S.card := ⟨min j q.val,lt_of_le_of_lt (min_le_right _ _) q.isLt⟩
  let a := fun j => e (idx j)
  have mono : Monotone a := fun i j h => e.monotone (show min i _ ≤ min j _ from min_le_min_right _ h)
  have pos (j : ℕ) : 0 < a j := by
    obtain ⟨l,hl,el⟩ := mem_image.mp (S.orderEmbOfFin_mem rfl (idx j))
    exact (hb.pos (Nat.le_of_lt_succ (mem_range.mp hl))).trans_eq el
  have a0 : a 0 = 1 := by
    have le : a 0 ≤ e z := e.monotone (show min 0 q.val ≤ z.val by simp)
    have := pos 0
    omega
  have qr : q.val ≤ r := by
    have lim : S.card ≤ r+1 := card_image_le.trans (card_range _).le
    omega
  have ar (j : ℕ) (hj : q.val ≤ j) : a j = n := by
    have e' : idx j = q := Fin.ext (min_eq_right hj)
    unfold a;rw [e',hq]
  have gt : 2 ≤ a 1 := by
    have qp : 0 < q.val := by by_contra! hq';have := ar 0 hq';omega
    have : a 0 < a 1 := e.strictMono (show min 0 q.val < min 1 q.val by omega)
    omega
  refine ⟨a,⟨a0,?_⟩,ar r qr,mono,gt⟩
  intro i hi
  by_cases le : q.val ≤ i
  · exact ⟨i,le_rfl,0,Nat.zero_le _,.inr (by rw [ar i le,ar (i+1) (by omega),a0,mul_one])⟩
  let x := a (i+1)
  have xg : 1 < x := gt.trans (mono (by omega))
  have ex : ∃ j, j ≤ r ∧ b j = x := by
    obtain ⟨j,hj,ej⟩ := mem_image.mp (S.orderEmbOfFin_mem rfl (idx (i+1)))
    exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),ej⟩
  have eq := Nat.find_spec ex
  have np : 0 < Nat.find ex := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,hb.1] at eq
    omega
  obtain ⟨u,hu,v,hv,op⟩ := hb.2 (Nat.find ex-1) (by omega)
  rw [Nat.sub_add_cancel np,eq.2] at op
  have parent (j : ℕ) (hj : j ≤ Nat.find ex-1) (lj : b j ≤ x) : ∃ t ≤ i, a t = b j := by
    have ne : b j ≠ x := fun he => Nat.find_min ex (show j < Nat.find ex by omega) ⟨by omega,he⟩
    obtain ⟨w,ew⟩ := enum _ (mem j (by omega))
    have lt : w < idx (i+1) := e.lt_iff_lt.mp (ew.trans_lt (lt_of_le_of_ne lj ne))
    change w.val < min (i+1) q.val at lt
    have e' : idx w.val = w := Fin.ext (min_eq_left (by omega))
    exact ⟨w.val,by omega,by unfold a;rw [e',ew]⟩
  have pu := hb.pos (by omega : u ≤ r)
  have pv := hb.pos (by omega : v ≤ r)
  have bounds : b u ≤ x ∧ b v ≤ x := by
    rcases op with f|f
    · omega
    rw [f];exact ⟨Nat.le_mul_of_pos_right _ pv,Nat.le_mul_of_pos_left _ pu⟩
  obtain ⟨j,hj,ej⟩ := parent u hu bounds.1
  obtain ⟨k,hk,ek⟩ := parent v hv bounds.2
  exact ⟨j,hj,k,hk,by rw [ej,ek];exact op⟩

lemma mass_nonneg (a : ℕ → ℕ) (i : ℕ) : 0 ≤ mass a i :=
  div_nonneg (lg_nonneg ((by decide : 0 < 2).trans_le (high_two a i))) (by positivity)

lemma Chain.loss (h : Chain a r) (hi : i ≤ r) :
    mass a i * (4/3:ℝ)^((exceptional a i).card / 2) ≤ 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => norm_num [mass,scale,high,h.1,exceptional]
    | succ i =>
      by_cases ne : a (i+1) = a i ^ 2
      · have e : exceptional a (i+1) = exceptional a i := by
          unfold exceptional
          rw [range_add_one,filter_insert,ite_eq_right (not_not.mpr ne)]
        rw [e]
        exact (mul_le_mul_of_nonneg_right (h.mass_step hi) (by positivity)).trans (ih i (by omega) (by omega))
      have count (j : ℕ) : (exceptional a (j+1)).card ≤ (exceptional a j).card+1 := by
        unfold exceptional;rw [range_add_one,filter_insert]
        split
        · exact card_insert_le _ _
        omega
      have le : (exceptional a (i+1)).card / 2 ≤ (exceptional a (i-1)).card / 2+1 := by
        have := count i
        by_cases e : i = 0
        · subst i;rw [Nat.zero_sub];omega
        have u := count (i-1)
        rw [Nat.sub_add_cancel (by omega)] at u
        omega
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) le)
        (mass_nonneg _ _)) ?_
      rw [pow_succ,mul_comm _ (4/3:ℝ),← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (show mass a (i+1)*(4/3) ≤ mass a (i-1) by
        linarith [h.mass_step2 hi ne]) (by positivity)).trans (ih _ (by omega) (by omega))

lemma Chain.linear_few (h : Chain a r) (hend : 1 / (2:ℝ)^C ≤ scale a r) :
    (exceptional a r).card ≤ 6*C+1 := by
  have hm := hend.trans (show scale a r ≤ mass a r from
    div_le_div_of_nonneg_right (lg_mono (h.pos le_rfl) (le_high le_rfl)) (by positivity))
  have b := (mul_le_mul_of_nonneg_right hm (by positivity)).trans (h.loss le_rfl)
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one] at b
  have l := b.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ (4/3)^3) C)
  rw [←pow_mul] at l
  have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 4/3)).mp l
  omega

end AMC
