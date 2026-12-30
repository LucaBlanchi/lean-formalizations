module
public import Proofs.Numerals

public import Proofs.Measurement
public import Proofs.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Complementary Hamming layers. The recursion is indexed by the remaining number of pairs. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ}


abbrev Label (n h : ℕ) := Bool × {s : Finset (Fin n) // s.card=h}

def target (x : Label n h) : ℝ := if x.1 then -1 else 1

def tone (i : Fin n) (x : Label n h) : ℝ := if i ∈ x.2.val then -1 else 1

def code (x : Label n h) : Cube (Fin n) :=
  fun i => if i ∈ x.2.val then !x.1 else x.1

attribute [local instance] DirectProduct.twoAtLeastTwo in
def ratio (b j : ℕ) : ℝ := b / ((b:ℝ)+2*j)

def step (z u t : ℝ) := z * (u+z*t)/(1+u*z*t)

def responseAt (b : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | j+1 => step z (ratio b (j+1)) (responseAt b z j)

@[simp] theorem target_sq (x : Label n h) : target x * target x = 1 := by
  unfold target;split <;> norm_num

@[simp] theorem tone_sq (i : Fin n) (x : Label n h) : tone i x * tone i x = 1 := by
  unfold tone;split <;> norm_num

@[simp] theorem code_phase (i : Fin n) (x : Label n h) :
    phase (code x) (some i) = target x * tone i x := by
  by_cases e : i ∈ x.2.val <;> cases t : x.1 <;> simp [phase,code,target,tone,e,t]

theorem layer_nonempty (hhn : 2*h < n) : Nonempty (Label n h) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=h)
    (by rw [card_univ,Fintype.card_fin];omega)
  exact ⟨false,s,hs⟩

theorem ratio_pos (hb : 0 < b) : 0 < ratio b j := by unfold ratio;positivity
theorem ratio_le (hb : 0 < b) : ratio b j ≤ 1 := by
  unfold ratio;rw [div_le_iff₀ (by positivity)];linarith [(Nat.cast_nonneg (α:=ℝ) j)]

theorem ratio_lt (hb : 0 < b) : ratio b (j+1) < 1 := by
  unfold ratio;rw [div_lt_iff₀ (by positivity)];push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) j)]

theorem ratio_step (hb : 0 < b) : ratio b (j+1) ≤ ratio b j := by
  unfold ratio
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast;linarith

theorem response_bounds (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) :
    0 < responseAt b z j ∧ responseAt b z j ≤ z := by
  induction j with
  | zero => exact ⟨hz,le_rfl⟩
  | succ j ih =>
    have hu := ratio_pos (j:=j+1) hb
    have hu' := ratio_le (j:=j+1) hb
    rw [responseAt,step]
    obtain ⟨ht,ht'⟩ := ih
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hz.le
    have hzt : z*responseAt b z j ≤ 1 := (mul_le_of_le_one_left ht.le hz').trans (ht'.trans hz')
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hzt)]

theorem response_step (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) :
    responseAt b z (j+1) ≤ responseAt b z j := by
  induction j with
  | zero => exact (response_bounds hb hz hz').2
  | succ j ih =>
    have hu := ratio_pos (j:=j+2) hb
    have hv := ratio_pos (j:=j+1) hb
    have hv' := ratio_le (j:=j+1) hb
    have hm := ratio_step (j:=j+1) hb
    have hx := (response_bounds (j:=j+1) hb hz hz').1
    have hy := (response_bounds (j:=j) hb hz hz').1
    have hxy : z*responseAt b z (j+1) ≤ 1 :=
      (mul_le_of_le_one_left hx.le hz').trans ((response_bounds hb hz hz').2.trans hz')
    conv => lhs;rw [responseAt,step]
    conv => rhs;rw [responseAt,step]
    refine le_trans (b:=step z (ratio b (j+1)) (responseAt b z (j+1))) ?_ ?_ <;>
      unfold step <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
      simp only [mul_assoc z] <;> apply mul_le_mul_of_nonneg_left _ hz.le
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr
        (pow_le_one₀ (show 0 ≤ z*responseAt b z (j+1) by positivity) hxy (n:=2)))]
    · nlinarith only [mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr ih))
        (sub_nonneg.mpr (pow_le_one₀ hv.le hv' (n:=2)))]

theorem response_low (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) :
    z^2 * responseAt b z j ≤ responseAt b z (j+1) := by
  have hu := ratio_pos (j:=j+1) hb
  obtain ⟨ht,ht'⟩ := response_bounds (j:=j) hb hz hz'
  rw [responseAt,step,le_div_iff₀ (by positivity)]
  have he := (mul_le_of_le_one_left ht.le hz').trans (ht'.trans hz')
  nlinarith only [mul_nonneg (mul_nonneg hz.le hu.le) (sub_nonneg.mpr
    (pow_le_one₀ (mul_nonneg hz.le ht.le) he (n:=2)))]

end DirectProduct.Layers
