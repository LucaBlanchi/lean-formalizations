module

public import Proofs.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Errors bounded at full-chain scale vanish in the early prefix. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology

variable {B r i j k J K H : ℕ} {a b : ℕ → ℕ} {v w : Fin B → ℝ} {M ε : ℝ}

lemma Shadow.lelg (h : Shadow a b r H) (hi : i ≤ r) : lg (b i) ≤ lg (a i) :=
  lg_mono (h.1 _ hi).1 (h.1 _ hi).2

lemma tiny_integer (hp : M < (2:ℝ)^(r-i)) (ha : 0 < j) (h : lg j*2^(r-i) ≤ M) :
    j = 1 := by
  by_contra ne
  have hh := lg_mono (by decide : 0 < 2) (show 2 ≤ j by omega)
  rw [lg_two] at hh
  exact hp.not_ge ((le_mul_of_one_le_left (by positivity) hh).trans h)

lemma shrink_error (hi : i ≤ r) (hj : j < i) (gap : i-j ≤ J)
    (le : lg (a j)-lg (b j) ≤ lg (a i)-lg (b i))
    (h : err a b r i ≤ M) (hm : 0 < M) :
    err a b r j ≤ M*2^J := by
  have h' : (lg (a j)-lg (b j))*2^(r-i) ≤ M :=
    (mul_le_mul_of_nonneg_right le (by positivity)).trans h
  rw [err,show r-j = r-i+(i-j) by omega,pow_add,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (2:ℝ)^(i-j))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) gap) hm.le)

lemma half_error (hi : i ≤ r) (hj : j < i) (h : err a b r j ≤ 2*ε) (he : 0 < ε) :
    (lg (a j)-lg (b j))*2^(r-i) ≤ ε := by
  rw [err,show r-j = r-i+(i-j) by omega,pow_add,←mul_assoc] at h
  have hp : (2:ℝ) ≤ 2^(i-j) := le_self_pow₀ (by norm_num) (by omega)
  exact le_of_mul_le_mul_right (h.trans (by rw [mul_comm];gcongr)) (by positivity)

set_option maxHeartbeats 600000 in
lemma early_bound (ha : Chain a r) (hb : Shadow a b r H) (slots : Slots a b r v w)
    (steps : ∀ i ≤ r, Step a b i)
    (offset : ∀ t u v, ∀ p q : ℕ, w t ≠ 0 → w u ≠ 0 →
      w t = w u/2^p + w v/2^q → p ≤ J)
    (sep : ∀ i j k, i+K ≤ r → j < i → k < i →
      ∀ z l, v z = scale a i → v l = scale a k →
      NaturalScale (w z) → NaturalScale (w l) →
      lg (a i) ≤ w z * 2^i + M → w l * 2^k ≤ lg (a k) →
      a i = a j + a k → a k ≤ a j →
      (lg (a i)-lg (a j)) * 2^(r-i) ≤ M →
      (lg (a i)-lg (a j)) * 2^(r-i) < ε)
    (gap : ∀ t, (v t-w t)*2^r ≤ M*2^J → (v t-w t)*2^r ≤ M)
    (big : M < (2:ℝ)^K) (hm : 0 < M) (he : 0 < ε) :
    ∀ i, i+K ≤ r → err a b r i ≤ M → err a b r i ≤ 2*ε := by
  have bzero : b 0 = 1 := by
    obtain ⟨hl,hu⟩ := hb.1 0 (Nat.zero_le _)
    rw [ha.1] at hu
    omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hK h
    have hi : i ≤ r := by omega
    have bg : M < (2:ℝ)^(r-i) := big.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have parent (j k : ℕ) (hj : j < i) (hk : k ≤ i) (e : b i = b j * b k)
        (le : lg (a j)-lg (b j) ≤ lg (a i)-lg (b i)) :
        (lg (a j)-lg (b j))*2^(r-i) ≤ ε := by
      have hh := hb.1 j (by omega)
      by_cases hj' : 1 < b j
      · have dist := offset_record slots hb offset hi hj hk e hj'
        have le' := shrink_error hi hj dist le h hm
        obtain ⟨t,vt,wt⟩ := slots j (by omega)
        have eq := slots_err (by omega : j ≤ r) vt wt
        rw [eq] at le'
        exact half_error hi hj (ih j hj (by omega) (eq.le.trans (gap t le'))) he
      have bj : b j = 1 := by omega
      have aux : (lg (a j)-lg (b j))*2^(r-i) ≤ M :=
        (mul_le_mul_of_nonneg_right le (by positivity)).trans h
      rw [bj,lg_one,sub_zero] at aux
      rw [bj,tiny_integer bg (ha.pos (by omega)) aux,sub_self,zero_mul]
      exact he.le
    rcases steps i hi with bi|bi|⟨j,hj,k,hk,op⟩
    · rw [err,bi,lg_one,sub_zero] at h ⊢
      rw [tiny_integer bg (ha.pos hi) h,lg_one,zero_mul]
      positivity
    · rw [err,bi,sub_self,zero_mul]
      positivity
    have hjp := ha.pos (by omega : j ≤ r)
    have hkp := ha.pos (by omega : k ≤ r)
    have hjb := (hb.1 j (by omega)).1
    have hkb := (hb.1 k (by omega)).1
    have lj := hb.lelg (by omega : j ≤ r)
    have lk := hb.lelg (by omega : k ≤ r)
    have eq0 (e : b i = b j) : b i = b j * b 0 := by rw [bzero,mul_one,e]
    rcases op with ⟨e,hle,eb⟩|⟨e,eb⟩
    · have l : lg (a j) ≤ lg (a i) := lg_mono hjp (by omega)
      have bound := parent j 0 hj (by omega) (eq0 eb) (by rw [eb];linarith)
      obtain ⟨z,vz,wz⟩ := slots i hi
      obtain ⟨t,vt,wt⟩ := slots k (by omega)
      have le : (lg (a i)-lg (a j))*2^(r-i) ≤ M := by
        apply le_trans _ h
        rw [err,eb]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have up : lg (a i) ≤ w z * 2^i + M := by
        rw [scale_at wz]
        have hl := le_mul_of_one_le_right (sub_nonneg.mpr (hb.lelg hi))
          (one_le_pow₀ (n:=r-i) (by norm_num : (1:ℝ) ≤ 2))
        exact sub_le_iff_le_add'.mp (hl.trans h)
      have ds := sep i j k hK hj hk z t vz vt ⟨_,i,wz⟩ ⟨_,k,wt⟩ up
        (by rw [scale_at wt];exact lk) e hle le
      rw [err,eb]
      linarith
    have ea := congrArg lg e
    rw [lg_prod hjp hkp] at ea
    rcases eb with eb|eb
    · have ebi := congrArg lg eb
      rw [lg_prod hjb hkb] at ebi
      have bj := parent j k hj hk.le eb (by linarith)
      have bk := parent k j hk hj.le (eb.trans (Nat.mul_comm _ _)) (by linarith)
      rw [err,ea,ebi]
      linarith
    have bj := parent j 0 hj (by omega) (eq0 eb) (by rw [eb];linarith [lg_nonneg hkp])
    have aux : lg (a k)*2^(r-i) ≤ M := by
      apply le_trans _ h
      rw [err,ea,eb]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [err,ea,eb,tiny_integer bg hkp aux,lg_one,add_zero]
    linarith

end AMC
