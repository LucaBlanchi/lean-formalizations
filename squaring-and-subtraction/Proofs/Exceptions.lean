module

public import Proofs.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bound on exceptional operations uniform over all signed programs. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {a : ℕ → ℤ} {s t j k f : ℕ}


theorem signed_gate (h : Program a t) (hk : k<t) :
    ∃ j≤k, ∃ l≤k, mag a (k+1) ≤ mag a j + mag a l ∨ mag a (k+1) = mag a j * mag a l := by
  obtain ⟨j,hj,l,hl,e⟩ := h.2 k hk
  refine ⟨j,hj,l,hl,?_⟩
  unfold mag
  rcases e with e|e|e <;> rw [e]
  · exact .inl (Int.natAbs_add_le _ _)
  · exact .inr (Int.natAbs_mul _ _)
  left;rw [sub_eq_add_neg]
  simpa using Int.natAbs_add_le (a j) (-a l)

theorem one_step (h : Program a t) (hk : k<t) : peak a (k+1) ≤ peak a k ^ 2 := by
  obtain ⟨i,hi,j,hj,e⟩ := signed_gate h hk
  have hm := Nat.mul_le_mul_right (peak a k) (show 2 ≤ peak a k from high_two _ _)
  change max (peak a k) (mag a (k+1)) ≤ _
  rw [sq];refine max_le (by omega) ?_
  rcases e with e|e
  · have h₁ : mag a i ≤ peak a k := le_high hi
    have h₂ : mag a j ≤ peak a k := le_high hj
    omega
  rw [e];exact Nat.mul_le_mul (le_high hi) (le_high hj)

theorem double_step (h : Program a t) (hk : k<t)
    (ne : mag a (k+1) ≠ peak a k ^ 2) : peak a (k+1) ≤ peak a (k-1) ^ 3 := by
  by_cases hv : k=0
  · subst k
    exact (one_step h hk).trans (Nat.pow_le_pow_right (by exact (show 0<2 by decide).trans_le (high_two _ _))
      (by decide : 2≤3))
  obtain ⟨i,hi,j,hj,e⟩ := signed_gate h hk
  have hs := one_step h (show k-1<t by omega)
  rw [Nat.sub_add_cancel (by omega)] at hs
  have hp : 2 ≤ peak a (k-1) := high_two (mag a) (k-1)
  have hc := Nat.mul_le_mul_right (peak a (k-1)^2) hp
  have h₁ : mag a i ≤ peak a (k-1)^2 := (le_high hi).trans hs
  have h₂ : mag a j ≤ peak a (k-1)^2 := (le_high hj).trans hs
  change max (peak a k) (mag a (k+1)) ≤ _
  rw [pow_succ' _ 2];refine max_le (by omega) ?_
  rcases e with e|e
  · omega
  rw [e]
  by_cases hi' : i<k
  · exact Nat.mul_le_mul (le_high (by omega)) h₂
  by_cases hj' : j<k
  · rw [mul_comm (mag a i)]
    exact Nat.mul_le_mul (le_high (by omega)) h₁
  rw [show i=k by omega,show j=k by omega] at e ⊢
  rw [show j=k by omega] at h₂
  have h' : mag a k ≠ peak a k := by
    intro he;exact ne (by rw [e,he,sq])
  have hg : mag a k ≤ peak a (k-1) := by
    rw [new_peak _ k] at h'
    exact le_of_not_ge (fun h => h' (max_eq_right h).symm)
  exact Nat.mul_le_mul hg h₂

theorem mass_step (h : Program a t) (hk : k<t) :
    mass (mag a) (k+1) ≤ mass (mag a) k := by
  have hs := lg_mono ((by decide : 0 < 2).trans_le (high_two _ _)) (one_step h hk)
  rw [lg_pow,Nat.cast_ofNat] at hs
  unfold mass scale
  rw [pow_succ];field_simp;linarith

theorem mass_step2 (h : Program a t) (hk : k<t) (ne : mag a (k+1) ≠ peak a k ^ 2) :
    4 * mass (mag a) (k+1) ≤ 3 * mass (mag a) (k-1) := by
  by_cases hp : k = 0
  · subst k
    have hu := signed_gate h hk
    obtain ⟨i,hi,j,hj,e⟩ := hu
    have he : mag a 1 ≤ 2 := by
      simp [Nat.eq_zero_of_le_zero hi,Nat.eq_zero_of_le_zero hj,mag,h.1] at e
      unfold mag;omega
    have he₀ : high (mag a) 0 = 2 := by simp [high,mag,h.1]
    have he₁ : high (mag a) 1 = 2 := by rw [high,he₀,max_eq_left he]
    unfold mass scale;rw [he₁,Nat.zero_sub,he₀];norm_num [lg,Real.logb_self_eq_one]
  have hs := lg_mono ((by decide : 0 < 2).trans_le (high_two _ _)) (double_step h hk ne)
  rw [lg_pow,Nat.cast_ofNat] at hs
  have eq : (2:ℝ)^(k+1) = 2^(k-1)*4 := by
    rw [show k+1 = (k-1)+2 by omega, pow_add]
    norm_num
  unfold mass scale
  rw [eq];field_simp;linarith

theorem mass_mono (h : Program a t) (hj : j ≤ k) (hk : k ≤ t) :
    mass (mag a) k ≤ mass (mag a) j := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (mass_step h hk).trans (ih (by omega))

theorem count (h : Program a t) {δ : ℝ} (_hd : 0 < δ) (hend : δ ≤ mass (mag a) t)
    (hk : k≤t) :
    (errors a k : ℝ) * δ ≤ 4*((1 - mass (mag a) k) + (1 - mass (mag a) (k-1))) := by
  induction k with
  | zero => norm_num [errors,mass,scale,high,mag,h.1,lg,Real.logb_self_eq_one]
  | succ k ih =>
    have prev := ih (by omega)
    rw [Nat.add_sub_cancel,errors]
    split
    · linarith [mass_mono h (show k-1 ≤ k+1 by omega) hk]
    next e =>
      push_cast
      linarith [mass_step2 h hk e,hend.trans (mass_mono h (show k-1≤t by omega) le_rfl)]

end AMC.Simulation
