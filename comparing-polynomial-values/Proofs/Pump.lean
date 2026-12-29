module

public import Proofs.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Any recurring cost bound on monic polynomial values is eventually permanent. -/
@[expose] public section
namespace AMC
open Filter Set Topology Polynomial

variable {p : ℤ[X]} {T U M D : ℕ}

theorem close_input (hp : p.Monic) (hd : 0 < p.natDegree) (hu : 2 ≤ U)
    (ht : T = U^4) (hw : weight p < U) :
    let f := (p.eval (T:ℤ)).toNat
    0 < p.eval (T:ℤ) ∧ T^p.natDegree ≤ 2*f ∧ f ≤ 2*T^p.natDegree ∧
      f*U < T^p.natDegree*(U+1) := by
  dsimp only
  have ht' : 1 ≤ T := by rw [ht]; exact Nat.one_le_of_lt (by positivity)
  have he := abs_le.mp (monic_bound hp ht')
  have hm : weight p * U < T := by
    rw [ht]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hw (by omega : 0 < U))
      (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have small : 2 * weight p < T :=
    lt_of_le_of_lt (by rw [mul_comm];exact Nat.mul_le_mul_left _ hu) hm
  let L := (T:ℤ)^(p.natDegree-1)
  have e : (T:ℤ)^p.natDegree = T * L := by
    unfold L
    conv_lhs => rw [← Nat.sub_add_cancel hd,pow_succ,mul_comm]
  have hl : 0 < L := by unfold L; positivity
  have hs : 2 * (weight p : ℤ) * L < (T:ℤ)^p.natDegree := by
    rw [e]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast small) hl
  have hp' : 0 < p.eval (T:ℤ) := by unfold L at hs; linarith
  have hq : (weight p : ℤ) * U * L < (T:ℤ)^p.natDegree := by
    rw [e]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) hl
  unfold L at hq hs
  refine ⟨hp',?_,?_,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hp'.le]
    linarith
  · zify
    rw [Int.toNat_of_nonneg hp'.le]
    linarith
  zify
  rw [Int.toNat_of_nonneg hp'.le]
  linarith only [hq,mul_le_mul_of_nonneg_right he.2 (by positivity : 0 ≤ (U:ℤ))]

def input (p : ℤ[X]) (t : ℕ) : ℕ := (p.eval (tower t : ℤ)).toNat

theorem poly_bounds (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∀ᶠ t : ℕ in atTop, 0 < p.eval (tower t : ℤ) ∧ tower t^p.natDegree ≤ 2*input p t ∧
      input p t ≤ 2*tower t^p.natDegree ∧
      input p t * tower (t-2) < tower t^p.natDegree*(tower (t-2)+1) := by
  filter_upwards [eventually_ge_atTop (weight p+3)] with t ht
  exact close_input hp hd (tower_big (t-2)) (by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ t),tower_add]
    rfl) (lt_of_lt_of_le (by omega : weight p < t-2) (tower_strict.id_le _))

theorem pump (hp : p.Monic) (hd : 0 < p.natDegree) (B : ℕ)
    (hf : ∃ᶠ t : ℕ in atTop, length (input p t) ≤ t+B) :
    PositiveCoeffs p ∧ ∀ᶠ t : ℕ in atTop, length (input p t) ≤ t+B := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (poly_bounds hp hd)
  obtain ⟨t,d,c,a,h,m,hlt,hcd,hc,ha,he,hq,hm,hht,hlh,hgap,_⟩ :=
    aligned_family (L+weight p+3) hd hf ((poly_bounds hp hd).mono fun _ hb => hb.2)
  have hdc : d < c := by omega
  obtain ⟨q,hq₁,hq₂⟩ := hq.replay ha hdc hc hm
  obtain ⟨pos,low,eq⟩ := hq₁ _ le_rfl (.inr hc)
  let M := (high a d)^(2^(t+B-c))
  have mh : M < tower (h-1) := by
    refine lt_of_le_of_lt ?_ (tower_strict (show d+(t+B-c) < h-1 by omega))
    rw [tower_add]
    exact Nat.pow_le_pow_left (ha.size (by omega)) _
  have small : weight p + M < tower h := by
    have hpw : weight p < tower (h-1) := (show weight p < h-1 by omega).trans_le (tower_strict.id_le _)
    have h₁ : tower h = tower (h-1)^2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ h),tower_add]
      rfl
    have h₂ := tower_big (h-1)
    rw [h₁]
    nlinarith
  have em : (tower h : ℤ)^(2^(t-h)) = tower t := by
    rw [← Nat.cast_pow,← tower_add,Nat.add_sub_of_le hht]
  have epi : p.eval ((tower h : ℤ)^(2^(t-h))) = (q (t+B)).eval (tower h : ℤ) := by
    rw [em,eq,he,input,Int.toNat_of_nonneg (hL t (by omega)).1.le]
  obtain ⟨matchq,hpos⟩ := expand_match (by positivity) small pos (by exact_mod_cast low) epi
  refine ⟨hpos,?_⟩
  filter_upwards [eventually_ge_atTop t] with t' ht'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht'
  obtain ⟨b,hb,hbq⟩ := hq₂ k
  obtain ⟨j,hj,ej⟩ := hbq _ le_rfl (.inr hc)
  rw [← matchq,expand_eval,← Nat.cast_pow,← tower_add,
    show h+k+(t-h) = t+k by omega] at ej
  have hr : Reaches (input p (t+k)) j :=
    ⟨_,hb.take hj,by rw [input,← ej,Int.toNat_natCast]⟩
  exact hr.le.trans (by omega)

end AMC
