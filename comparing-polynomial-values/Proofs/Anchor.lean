module

public import Proofs.Early
public import Proofs.Align
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Locating a run of squares with a dyadically aligned shadow. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology

variable {B r i j k J K H c d U : ℕ} {a b : ℕ → ℕ} {v w : Fin B → ℝ} {M ε : ℝ}

lemma Shadow.pivot (ha : Chain a r) (h : Shadow a b r H) (hH : H ≤ c) (hU : 0 < U)
    (hbig : U^(2^(r-c)) < b r) (hp : PowerTwo (b r))
    (hclose : lg (a r)-lg (b r) ≤ M) :
    ∃ i ≤ c, U < b i ∧ PowerTwo (b i) ∧ lg (a i)-lg (b i) ≤ M := by
  by_contra! hno
  have ub (i : ℕ) (hi : i ≤ r) (hp : PowerTwo (b i)) (hcl : lg (a i)-lg (b i) ≤ M) :
      b i ≤ U^(2^(i-c)) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hcut : i ≤ c
      · rw [Nat.sub_eq_zero_of_le hcut,pow_zero,pow_one]
        exact le_of_not_gt fun hl => (hno i hcut hl hp).not_ge hcl
      obtain _|i := i
      · omega
      have parent (j : ℕ) (hj : j ≤ i) (hpj : PowerTwo (b j))
          (hcj : lg (a j)-lg (b j) ≤ M) : b j ≤ U^(2^(i-c)) :=
        (ih j (by omega) (by omega) hpj hcj).trans (Nat.pow_le_pow_right hU
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [show i.succ-c = i-c+1 by omega,pow_succ,pow_mul,sq]
      rcases h.2 i hi (by omega) with ⟨j,hj,e,hle⟩|⟨j,hj,k,hk,e,ea⟩
      · rw [e] at hp hcl ⊢
        have := lg_mono (ha.pos (by omega)) hle
        exact (parent j hj hp (by linarith)).trans (Nat.le_mul_of_pos_right _ (by positivity))
      rw [e] at hp hcl ⊢
      have hj' := h.1 j (by omega)
      have hk' := h.1 k (by omega)
      rw [ea,lg_prod (ha.pos (by omega)) (ha.pos (by omega)),lg_prod hj'.1 hk'.1] at hcl
      exact Nat.mul_le_mul
        (parent j hj (hp.of_dvd (dvd_mul_right _ _)) (by linarith [h.lelg (by omega : k ≤ r)]))
        (parent k hk (hp.of_dvd (dvd_mul_left _ _)) (by linarith [h.lelg (by omega : j ≤ r)]))
  exact hbig.not_ge (ub r le_rfl hp hclose)

lemma quiet_shift (_ha : Chain a r) (hb : Shadow a b r H) (slots : Slots a b r v w)
    (compatible : ∀ i j, v i = v j → w i = w j)
    (quiet : Quiet a r d c) (hc : c ≤ r) (lo : d ≤ i) (hi : i ≤ c) :
    b c = b i ^ (2^(c-i)) ∧ err a b r c = err a b r i := by
  obtain ⟨t,vt,wt⟩ := slots i (by omega)
  obtain ⟨z,vz,wz⟩ := slots c hc
  have eq : v z = v t := by
    rw [vz,vt,scale,scale,quiet.power lo hi,lg_pow]
    push_cast
    conv_lhs => rhs; rw [←Nat.sub_add_cancel hi,pow_add]
    field_simp
  have eq' := compatible _ _ eq
  refine ⟨lg_inj (hb.1 c hc).1 (by have := (hb.1 _ (hi.trans hc)).1;positivity) ?_,?_⟩
  · rw [lg_pow,←scale_at wt,←scale_at wz,eq',←mul_assoc]
    push_cast
    rw [mul_comm _ (w t),mul_assoc,←pow_add,Nat.sub_add_cancel hi]
  rw [slots_err hc vz wz,slots_err (hi.trans hc) vt wt,eq,eq']

lemma quiet_anchor {t C D W : ℕ} (ha : Chain a (t+C)) (hb : Shadow a b (t+C) H)
    (slots : Slots a b (t+C) v w) (compatible : ∀ i j, v i = v j → w i = w j)
    (hD : 0 < D) (last : b (t+C) = tower t ^ D)
    (close : lg (a (t+C))-lg (b (t+C)) ≤ M) (hm : 0 < M)
    (sh : Quiet a (t+C) d c) (hd : H ≤ d) (hj : J ≤ d)
    (hc : c ≤ t+C) (gap : d+(t+C-c)+J+2 ≤ c) (suff : t+C-d ≤ W)
    (al : Aligned b (t+C) J) (ht : d+(t+C-c) < t) :
    ∃ m : ℕ, 0 < m ∧ b c = tower (c-J) ^ m ∧ err a b (t+C) c ≤ M*2^W := by
  have hpow : (high a d)^(2^(t+C-c)) < b (t+C) := by
    refine lt_of_le_of_lt ?_ ((tower_strict ht).trans_le ?_)
    · rw [tower_add]
      exact Nat.pow_le_pow_left (ha.size (by omega : d ≤ t+C)) _
    rw [last];exact Nat.le_self_pow hD.ne' _
  obtain ⟨i,hi,hu,⟨k,pk⟩,le⟩ := hb.pivot ha (by omega : H ≤ c)
    (by have := high_two a d; omega : 0 < high a d) hpow
    (by rw [last];exact (show PowerTwo (tower t) from ⟨_,rfl⟩).pow _) close
  have hdi : d < i := by
    by_contra! l
    exact hu.not_ge ((hb.1 _ (hi.trans hc)).2.trans (le_high l))
  obtain ⟨m,hm'⟩ := al _ (hi.trans hc) k pk
  obtain ⟨eq,eq'⟩ := quiet_shift ha hb slots compatible sh hc hdi.le hi
  refine ⟨m,?_,?_,?_⟩
  · by_contra! l
    rw [pk,hm',show m = 0 by omega,mul_zero,pow_zero] at hu
    have := high_two a d
    omega
  · rw [eq,pk,hm',tower,← pow_mul,← pow_mul,
      show c-J = (i-J)+(c-i) by omega,pow_add]
    congr 1
    ring
  rw [eq',err]
  exact (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (2:ℝ)^(t+C-i))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hm.le)

end AMC
