module

public import Proofs.Tight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous integer projection, with the original operands recorded. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology

variable {B r i j k K : ℕ} {a b : ℕ → ℕ} {v w : Fin B → ℝ}

def Slots (a b : ℕ → ℕ) (r : ℕ) (v w : Fin B → ℝ) :=
  ∀ i ≤ r, ∃ t, v t = scale a i ∧ w t = scale b i

def Step (a b : ℕ → ℕ) (i : ℕ) : Prop :=
  b i = 1 ∨ b i = a i ∨ ∃ j < i, ∃ k < i,
   (a i = a j + a k ∧ a k ≤ a j ∧ b i = b j) ∨
   (a i = a j * a k ∧ (b i = b j * b k ∨ b i = b j))

lemma scale_at {x : ℝ} (e : x = scale b i) : x * 2^i = lg (b i) := by
  rw [e,scale,div_mul_cancel₀ _ (by positivity)]

lemma record_all (ha : Chain a r) (hb : Shadow a b r K) (slots : Slots a b r v w)
    (hstep : ∀ t j k, ∀ p q : ℕ, v t = v j / 2^p + v k / 2^q →
      ∃ u z, Operand (w j) p u ∧ Operand (w k) q z ∧ w t = u + z)
    (hadd : ∀ i ≤ r, (i ≤ K ∧ ∀ j ≤ i, ∀ t, v t = scale a j → w t = v t) ∨
      ∀ p t q, |v t - v q / 2 ^ p| ≤ 1 / 2^i → Operand (w q) p (w t)) :
    ∀ i ≤ r, Step a b i := by
  intro i hi
  have bi := (hb.1 i hi).1
  have zero (e : lg (b i) = 0) : Step a b i :=
    .inl (lg_inj bi (by decide) (by simpa using e))
  obtain ⟨t,vt,wt⟩ := slots i hi
  have ee := scale_at wt
  cases i with
  | zero =>
    have := (hb.1 0 hi).2
    rw [ha.1] at this
    exact .inl (by omega)
  | succ i =>
    obtain ⟨j,hj,k,hk,e⟩ := ha.2 i hi
    rcases e with e|e
    · rcases hadd _ hi with ⟨_,early⟩|late
      · rw [early _ le_rfl _ vt,scale_at vt] at ee
        exact .inr (.inl (lg_inj bi (ha.pos hi) ee.symm))
      have larger {j k : ℕ} (hj : j ≤ i) (hk : k ≤ i) (le : a k ≤ a j)
          (e : a (i+1) = a j + a k) : Step a b (i+1) := by
        obtain ⟨s,vs,ws⟩ := slots j (by omega)
        have eq : |v t - v s / 2^(i+1-j)| ≤ 1 / 2^(i+1) := by
          rw [vt,vs,scale,scale,scale_eq (by omega : j ≤ i+1),e]
          exact close_to_larger (ha.pos (by omega)) le
        rcases late _ _ _ eq with eq|⟨_,eq⟩
        · rw [eq,unscale (by omega : j ≤ i+1),scale_at ws] at ee
          exact .inr (.inr ⟨j,by omega,k,by omega,.inl ⟨e,le,
            lg_inj bi (hb.1 _ (by omega : j ≤ r)).1 ee.symm⟩⟩)
        rw [eq,zero_mul] at ee
        exact zero ee.symm
      rcases le_total (a k) (a j) with hh|hh
      · exact larger hj hk hh e
      exact larger hk hj hh (e.trans (Nat.add_comm _ _))
    obtain ⟨s,vs,ws⟩ := slots j (by omega)
    obtain ⟨z,vz,wz⟩ := slots k (by omega)
    have ve : v t = v s / 2^(i+1-j) + v z / 2^(i+1-k) := by
      rw [vt,vs,vz,scale,scale,scale,scale_eq (by omega : j ≤ i+1),
        scale_eq (by omega : k ≤ i+1),e,lg_prod (ha.pos (by omega)) (ha.pos (by omega)),add_div]
    obtain ⟨x,y,hx,hy,et⟩ := hstep _ _ _ _ _ ve
    rw [et,add_mul] at ee
    have bj := (hb.1 j (by omega)).1
    have bk := (hb.1 k (by omega)).1
    rcases hx with hx|⟨_,hx⟩ <;> rcases hy with hy|⟨_,hy⟩ <;>
      rw [hx,hy] at ee
    · rw [unscale (by omega : j ≤ i+1),unscale (by omega : k ≤ i+1),
        scale_at ws,scale_at wz,← lg_prod bj bk] at ee
      exact .inr (.inr ⟨j,by omega,k,by omega,.inr ⟨e,.inl (lg_inj bi (by positivity) ee.symm)⟩⟩)
    · rw [unscale (by omega : j ≤ i+1),scale_at ws,zero_mul,add_zero] at ee
      exact .inr (.inr ⟨j,by omega,k,by omega,.inr ⟨e,.inr (lg_inj bi bj ee.symm)⟩⟩)
    · rw [unscale (by omega : k ≤ i+1),scale_at wz,zero_mul,zero_add] at ee
      exact .inr (.inr ⟨k,by omega,j,by omega,.inr ⟨e.trans (Nat.mul_comm _ _),.inr (lg_inj bi bk ee.symm)⟩⟩)
    rw [zero_mul,add_zero] at ee
    exact zero ee.symm

def err (a b : ℕ → ℕ) (r i : ℕ) : ℝ := (lg (a i)-lg (b i))*2^(r-i)

lemma slots_err (hi : i ≤ r) {z : Fin B} (hv : v z = scale a i) (hw : w z = scale b i) :
    err a b r i = (v z-w z)*2^r := by
  rw [err,←scale_at hv,←scale_at hw,← sub_mul,mul_assoc,←pow_add,Nat.add_sub_of_le hi]

lemma offset_record {J : ℕ} (slots : Slots a b r v w) (hb : Shadow a b r K)
    (offset : ∀ t u v, ∀ p q : ℕ, w t ≠ 0 → w u ≠ 0 →
      w t = w u/2^p + w v/2^q → p ≤ J)
    (hi : i ≤ r) (hj : j < i) (hk : k ≤ i)
    (h : b i = b j * b k) (bj : 1 < b j) : i-j ≤ J := by
  obtain ⟨t,_,wt⟩ := slots i hi
  obtain ⟨u,_,wu⟩ := slots j (by omega)
  obtain ⟨z,_,wz⟩ := slots k (by omega)
  have bk := (hb.1 k (by omega)).1
  have ee : 1 < b i := by rw [h];exact bj.trans_le (Nat.le_mul_of_pos_right _ bk)
  apply offset t u z (i-j) (i-k)
  · rw [wt,scale];exact (div_pos (lg_pos ee) (by positivity)).ne'
  · rw [wu,scale];exact (div_pos (lg_pos bj) (by positivity)).ne'
  rw [wt,wu,wz,scale,scale,scale,scale_eq hj.le,scale_eq hk,h,lg_prod (by omega) bk,add_div]

end AMC
