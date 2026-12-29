module

public import Proofs.OrdinaryPump
public import Proofs.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Completing a prescribed jet while keeping an outer polynomial positive. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {m e l : ℕ} {G Q : ℤ[X]} {L H : ℤ}

def Initial (G : ℤ[X]) (e : ℕ) :=
  Pos G ∧ 0 < e ∧ 0 < G.coeff e ∧ ∀ i, 0 < i → i < e → G.coeff i = 0

def stretch (Q : ℤ[X]) (L : ℤ) := C L * Q * X

lemma stretch_coeff (Q : ℤ[X]) (L : ℤ) (i l : ℕ) :
    ((stretch Q L)^i).coeff l = if i ≤ l then L^i * (Q^i).coeff (l-i) else 0 := by
  rw [stretch,mul_pow,coeff_mul_X_pow',mul_pow,← map_pow,coeff_C_mul]

lemma stretch_growth (hm : Q.Monic) (hl : 0 < L) : Growth (stretch Q L) := by
  constructor
  · rw [stretch,natDegree_mul_X (mul_ne_zero (C_ne_zero.mpr hl.ne') hm.ne_zero)]
    omega
  rw [stretch,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_X,hm.leadingCoeff,leadingCoeff_C]
  simpa

lemma comp_coeff {R : Type*} [CommRing R] (G V : R[X]) (l : ℕ) :
    (G.comp V).coeff l = ∑ i ∈ range (G.natDegree+1),G.coeff i * (V^i).coeff l := by
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp,finsetSum_coeff]
  simp only [C_mul_comp,pow_comp,X_comp,coeff_C_mul]

lemma stretch_filled (Q : ℤ[X]) (L H : ℤ) (m : ℕ) (i : ℕ) (hl : l < m+i) :
    ((stretch (fill m Q H) L)^i).coeff l = ((stretch Q L)^i).coeff l := by
  rw [stretch_coeff,stretch_coeff]
  split
  · rw [fill_pow_low _ _ _ (by omega)]
  rfl

lemma stretch_low (Q : ℤ[X]) (L H : ℤ) (m : ℕ) (ini : Initial G e) (h : l < m+e) :
    (G.comp (stretch (fill m Q H) L)).coeff l = (G.comp (stretch Q L)).coeff l := by
  rw [comp_coeff,comp_coeff]
  apply sum_congr rfl
  intro i _
  by_cases z : i = 0
  · rw [z,pow_zero,pow_zero]
  rcases lt_or_ge i e with u|u
  · rw [ini.2.2.2 _ (by omega) u,zero_mul,zero_mul]
  rw [stretch_filled _ _ _ _ _ (by omega)]

lemma fill_large (unit : Q.coeff 0 = 1) (hm : 1 ≤ m) (Z : ℤ) (hz : 0 ≤ Z) :
    ∃ H : ℤ, ∀ i ≤ m, ∀ l, m ≤ l → 0 ≤ (fill m Q H ^ i).coeff l ∧
      (l ≤ i*(2*m-1) → Z < (fill m Q H ^ i).coeff l) := by
  let M := 1 + ∑ i ∈ range m, |Q.coeff i|
  have h : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have le (i : ℕ) (hi : i < m) : |Q.coeff i| ≤ M := by
    have := single_le_sum (f := fun i => |Q.coeff i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)
    unfold M; omega
  let U (a : ℕ) : ℤ := Fintype.card (Fin a → Cell m) * M^a + Z
  let H : ℤ := ((range (m+1)).sup (fun a => (U a).toNat) : ℕ) + (1:ℤ)
  have pos : 0 < H := by unfold H; positivity
  refine ⟨H,fun i hi l lo => ?_⟩
  have large : U i < H := by
    have v : (U i).toNat ≤ (range (m+1)).sup (fun a => (U a).toNat) :=
      le_sup (f := fun a => (U a).toNat) (mem_range.mpr (by omega))
    unfold H; omega
  by_cases b : l ≤ i*(2*m-1)
  · have u := fill_grow unit hm h le pos Z hz large lo b
    exact ⟨hz.trans u.le,fun _ => u⟩
  exact ⟨fill_high hi pos (not_le.mp b),fun h => (b h).elim⟩

lemma grow_complete (ini : Initial G e) (hm : G.natDegree ≤ m) (unit : Q.coeff 0 = 1)
    (hl : 0 < L) (low : ∀ i < m+e, 0 ≤ (G.comp (stretch Q L)).coeff i) :
    ∃ V : ℤ[X], Growth V ∧ Pos (G.comp V) ∧
       ∀ F : ℤ[X], ∀ i ≤ m, (F.comp V).coeff i = (F.comp (stretch Q L)).coeff i := by
  obtain ⟨pos,ep,eg,early⟩ := ini
  have ed : e ≤ G.natDegree := le_of_not_gt (fun h => eg.ne' (coeff_eq_zero_of_natDegree_lt h))
  have mp : 1 ≤ m := by omega
  let S := range (G.natDegree+1)
  let Y (i : ℕ) := G.coeff i * (weight ((stretch Q L)^i) : ℤ)
  let Z := ∑ i ∈ S, Y i
  have yn (i : ℕ) : 0 ≤ Y i := mul_nonneg (pos i) (by positivity)
  have zn : 0 ≤ Z := sum_nonneg fun i _ => yn i
  obtain ⟨H,hH⟩ := fill_large unit mp Z zn
  let V := stretch (fill m Q H) L
  refine ⟨V,stretch_growth (fill_monic Q m H) hl,fun l => ?_,fun F i hi => ?_⟩
  · by_cases lo : l < m+e
    · rw [stretch_low Q L H m ⟨pos,ep,eg,early⟩ lo];exact low _ lo
    have nonneg (i : ℕ) (hi : i ∈ S) (hle : m+i ≤ l) : 0 ≤ G.coeff i * (V^i).coeff l := by
      have hh := mem_range.mp hi
      rw [show V = _ from rfl,stretch_coeff,ite_eq_left (by omega)]
      exact mul_nonneg (pos i) (mul_nonneg (pow_pos hl _).le ((hH i (by omega) _ (by omega)).1))
    rw [comp_coeff]
    by_cases large : m+G.natDegree ≤ l
    · exact sum_nonneg fun i hi => nonneg i hi (by have := mem_range.mp hi;omega)
    have big : Z < G.coeff e * (V^e).coeff l := by
      rw [show V = _ from rfl,stretch_coeff,ite_eq_left (by omega)]
      have b : l-e ≤ e*(2*m-1) := (show l-e ≤ 2*m-1 by omega).trans (Nat.le_mul_of_pos_left _ ep)
      have h := (hH e (by omega) (l-e) (by omega)).2 b
      exact h.trans_le ((le_mul_of_one_le_left (zn.trans h.le) (one_le_pow₀ (by omega))).trans
        (le_mul_of_one_le_left (by exact mul_nonneg (pow_pos hl _).le (zn.trans h.le)) (by omega)))
    have term (i : ℕ) (hi : i ∈ S) :
        (if e = i then Z else 0)-Y i ≤ G.coeff i * (V^i).coeff l := by
      split
      · subst i;exact (sub_le_self _ (yn e)).trans big.le
      rw [zero_sub]
      by_cases sh : m+i ≤ l
      · exact (neg_nonpos.mpr (yn i)).trans (nonneg i hi sh)
      rw [show V = _ from rfl,stretch_filled _ _ _ _ _ (by omega)]
      unfold Y
      rw [←mul_neg]
      exact mul_le_mul_of_nonneg_left (by have := coeff_weight ((stretch Q L)^i) l;omega) (pos i)
    have h := sum_le_sum term
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (show e ∈ S from mem_range.mpr (by omega))] at h
    exact (sub_self Z).symm.le.trans h
  rw [comp_coeff,comp_coeff]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · rw [hj,pow_zero,pow_zero]
  rw [show V = _ from rfl,stretch_filled _ _ _ _ _ (by omega)]

end PolyPowers
