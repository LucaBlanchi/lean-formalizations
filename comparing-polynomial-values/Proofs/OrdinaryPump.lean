module

public import Proofs.Rounding
public import Proofs.Evaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The qualitative substitution criterion, without a monicity hypothesis. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology Polynomial

variable {p : ℤ[X]} {T : ℕ}

lemma grow_input (hd : 0 < p.natDegree) (hl : 0 < p.leadingCoeff) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, (N:ℤ) < p.eval (n:ℤ) := by
  filter_upwards [eventually_gt_atTop (weight p+N+1)] with n hn
  have hw := (abs_le.mp (weight_bound p (show 1 ≤ n by omega))).1
  let A := (n:ℤ)^(p.natDegree-1)
  have he : (n:ℤ)^p.natDegree = n*A := by
    unfold A
    rw [←pow_succ',Nat.sub_add_cancel hd]
  rw [he] at hw
  change -(weight p * A) ≤ _ at hw
  have a : 1 ≤ A := one_le_pow₀ (by omega)
  have e : (weight p:ℤ) + N < p.leadingCoeff*n := by
    have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ p.leadingCoeff from hl) (show (0:ℤ) ≤ n by omega)
    omega
  linarith [mul_lt_mul_of_pos_right e (by omega : 0 < A),
    mul_le_mul_of_nonneg_left a (by omega : (0:ℤ) ≤ N)]

set_option maxHeartbeats 900000 in
lemma recover_denominator {D L d W : ℕ} (hD : 0 < D) (hd : 0 < d) (lpos : 0 < L)
    (F : ℕ → ℤ[X]) (deg : ∀ t, (F t).natDegree = d)
    (lc : ∀ t, (F t).leadingCoeff = L) (sizeF : ∀ t, weight (F t) ≤ W)
    (C₀ N₀ : ℕ)
    (hf : ∀ᶠ t : ℕ in atTop, ∃ x : ℕ, input (F t) t = D*x ∧ length x ≤ t+C₀) :
    ∃ t ≥ N₀, PositiveCoeffs (F t) ∧ C (D:ℤ) ∣ F t := by
  let f (t : ℕ) := input (F t) t / D
  let ε := lg (4*L+1)-lg (4*L)
  have ep : 0 < ε := sub_pos.mpr (Real.logb_lt_logb (by norm_num) (by positivity)
    (by exact_mod_cast show 4*L < 4*L+1 by omega))
  let N := 4*W+2*D+N₀+4
  have size (t : ℕ) (ht : N ≤ t) : 4*weight (F t) ≤ tower (t-2) :=
    (show 4*weight (F t) ≤ t-2 by unfold N at ht;have := sizeF t;omega).trans (tower_strict.id_le _)
  have ex (t : ℕ) (ht : N ≤ t) := ordinary_close
    (by rw [deg];exact hd : 0 < (F t).natDegree) (by rw [lc];omega) (size t ht) (by unfold N at ht;omega)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hf
  have bound : ∀ᶠ t : ℕ in atTop, Reaches (f t) (t+C₀) ∧
      |lg (f t)-lg (tower t^d)| ≤ lg (4*L+4)+lg D := by
    filter_upwards [hf,eventually_ge_atTop N] with t he ht'
    obtain ⟨x,xe,ht⟩ := he
    obtain ⟨pos,_,_,b⟩ := ex t ht'
    have pi : 0 < input (F t) t := by unfold input;omega
    rw [xe] at pi
    have xp := Nat.pos_of_mul_pos_left pi
    simp only [f,xe,Nat.mul_div_cancel_left _ hD]
    refine ⟨longer xp ht,?_⟩
    rw [xe,lg_prod hD xp,deg,lc,Int.toNat_natCast] at b
    exact abs_le.mpr ⟨by linarith [abs_le.mp b,lg_nonneg hD],by linarith [abs_le.mp b,lg_nonneg hD]⟩
  obtain ⟨t,l,c,a,h,m,hlt,hcd,hc,ha,he,hq,hht,hlh,hgap,pm,lo,smallE⟩ :=
    soft_alignment (N+k) hd (add_pos_of_pos_of_nonneg (lg_pos (by omega)) (lg_nonneg hD)) ep bound
  let p := F t
  have hd' : 0 < p.natDegree := by rw [show p = F t from rfl,deg];exact hd
  have hp := sizeF t
  have eqFinal : D*a (t+C₀) = input p t := by
    obtain ⟨x,xe,_⟩ := hk t (by omega)
    rw [he,show f t = x by unfold f;rw [xe,Nat.mul_div_cancel_left _ hD]]
    exact xe.symm
  let M := (high a l)^(2^(t+C₀-c))
  have mh : M < tower (h-1) := by
    refine lt_of_le_of_lt ?_ (tower_strict (show l+(t+C₀-c) < h-1 by omega))
    rw [tower_add]
    exact Nat.pow_le_pow_left (ha.size (by omega)) _
  have small : weight p + D*M < tower h ∧ 2*(D*M) ≤ tower h := by
    have hpw : weight p < tower (h-1) :=
      (show weight p < h-1 by unfold p;unfold N at hlh;omega).trans_le (tower_strict.id_le _)
    have mul : 2*D ≤ tower (h-1) := (show 2*D ≤ h-1 by unfold N at hlh;omega).trans (tower_strict.id_le _)
    have h₁ : tower h = tower (h-1)^2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ h),tower_add]
      rfl
    have h₂ := tower_big (h-1)
    rw [h₁]
    constructor <;> nlinarith [Nat.mul_le_mul mul mh.le]
  obtain ⟨pos,blo,bup,_⟩ := ex t (by omega)
  rw [lc,Int.toNat_natCast] at blo bup
  have exactAt : a c = tower h ^ m := by
    let V := tower t^p.natDegree
    let y := tower h ^ m
    obtain ⟨u,eu,su,du⟩ := hq.suffix_poly hcd (by omega)
    let q := C D * u
    have eq : q.eval (a c) = input p t := by rw [show q = _ from rfl,eval_mul,eval_C,eu,eqFinal]
    have dq := (natDegree_C_mul_le D u).trans du
    have sz' : 2*q.eval 1 ≤ tower h := by
      rw [show q = _ from rfl,eval_mul,eval_C]
      exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D su)).trans small.2
    have vy : y ≤ tower (t-2) :=
      ((lo.trans (le_high le_rfl)).trans (ha.size (by omega))).trans (tower_mono (by omega))
    have ev : V = tower h^(2^(t-h)*p.natDegree) := by
      rw [pow_mul,←tower_add,Nat.add_sub_of_le hht]
    have round : ∃ j : ℕ, j * V ≤ q.eval y ∧ 2*q.eval y ≤ 2*(j*V)+V := by
      rw [ev];exact poly_split q _ _ _ sz'
    have vbig : tower h ≤ V := (tower_mono hht).trans (Nat.le_self_pow hd'.ne' _)
    have yp : 0 < y := by unfold y;have := tower_big h;positivity
    refine no_round q lo lpos ((show 0 < tower h by have := tower_big h;omega).trans_le vbig)
      round (sz'.trans vbig) (ratio_step q lo dq yp lpos smallE) ?_ ?_
    · rw [eq];exact blo
    rw [eq];exact bup y vy
  obtain ⟨q,hq₁,_⟩ := hq.replay ha hcd (by omega) exactAt
  obtain ⟨qpos,low,eq⟩ := hq₁ _ le_rfl (.inr (by omega))
  have em : (tower h : ℤ)^(2^(t-h)) = tower t := by
    rw [← Nat.cast_pow,← tower_add,Nat.add_sub_of_le hht]
  have epi : p.eval ((tower h : ℤ)^(2^(t-h))) = (C (D:ℤ)*q (t+C₀)).eval (tower h : ℤ) := by
    rw [em,eval_mul,eval_C,eq,←Nat.cast_mul,eqFinal,input,Int.toNat_of_nonneg pos.le]
  have low' : (C (D:ℤ)*q (t+C₀)).eval 1 ≤ (↑(D*M):ℤ) := by
    rw [eval_mul,eval_C,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (show _ ≤ (M:ℤ) by unfold M;push_cast;exact low) (by positivity)
  obtain ⟨matched,pp⟩ := expand_match (by positivity) small.1 ((PositiveCoeffs.const D).mul qpos) low' epi
  refine ⟨t,by unfold N at hlt;omega,pp,(C_dvd_iff_dvd_coeff _ _).mpr ?_⟩
  intro i
  change (D:ℤ) ∣ p.coeff i
  rw [←coeff_expand_mul (show 0 < 2^(t-h) by positivity) p i,matched,coeff_C_mul]
  exact dvd_mul_right _ _

lemma ordinary_pump (hd : 0 < p.natDegree) (hl : 0 < p.leadingCoeff) (C : ℕ)
    (hf : ∀ᶠ t : ℕ in atTop, length (input p t) ≤ t+C) : PositiveCoeffs p := by
  obtain ⟨_,_,pos,_⟩ := recover_denominator (D:=1) (by decide) hd
    (show 0 < p.leadingCoeff.toNat by omega) (fun _ => p) (fun _ => rfl)
    (fun _ => (Int.toNat_of_nonneg hl.le).symm) (W:=weight p) (fun _ => le_rfl) C 0
    (hf.mono fun t ht => ⟨input p t,by simp,ht⟩)
  exact pos

end AMC

namespace PolyPowers
open AMC Polynomial Filter

def Growth (p : ℤ[X]) := 0 < p.natDegree ∧ 0 < p.leadingCoeff
def Cheaper (f g : ℤ[X]) := ∃ B, ∀ᶠ n : ℕ in atTop,
  length (f.eval (n:ℤ)).toNat ≤ length (g.eval (n:ℤ)).toNat + B

def Substitution (f g : ℤ[X]) := ∀ W : ℤ[X], Growth W → Pos (g.comp W) → Pos (f.comp W)

variable {f g : ℤ[X]}

lemma Growth.comp (hf : Growth f) (hg : Growth g) : Growth (f.comp g) := by
  exact ⟨by rw [natDegree_comp];exact Nat.mul_pos hf.1 hg.1,
    by rw [leadingCoeff_comp hg.1.ne'];exact mul_pos hf.2 (pow_pos hg.2 _)⟩

lemma substitution (hf : Growth f) (hg : Growth g) (h : Cheaper f g) : Substitution f g := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  intro W hw hp
  obtain ⟨C,c⟩ := horner (hg.comp hw).2 hp
  refine ordinary_pump (hf.comp hw).1 (hf.comp hw).2 (C+B+1) ?_
  filter_upwards [tower_strict.tendsto_atTop.eventually (grow_input hw.1 hw.2 N)] with t ht
  have ep : 0 < W.eval (tower t:ℤ) := by omega
  have b := hN (input W t) (by unfold input;omega)
  obtain ⟨x,xe,a,ha,⟨j,hj,ej⟩,_⟩ := c (tower t) (by have := tower_big t;omega)
  have le : length x ≤ length (tower t)+C := (Reaches.le ⟨a,ha.take hj,ej⟩).trans hj
  rw [eval_comp] at xe
  rw [input,Int.toNat_of_nonneg ep.le,←xe,Int.toNat_natCast] at b
  rw [input,eval_comp]
  have := (tower_reaches t).le
  omega

end PolyPowers
