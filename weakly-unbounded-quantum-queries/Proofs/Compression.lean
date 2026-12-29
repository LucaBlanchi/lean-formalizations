module

public import Proofs.Masks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Mask components can change direction with the required labels, but
their norms are independent of those labels. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {V A W : Type} [Fintype W] [AddCommGroup V] [Fintype V] {q m : ℕ}

theorem phase_sq (p : Path A q) (x : Cube A) : phase p x * phase p x = 1 := by
  simp [phase,← prod_mul_distrib]

theorem Form.compress (L : Form V) (e : Tables m × V ↪ A)
    {u : Cube A → W → ℝ} (h : Batch A W q u) :
    ∃ (a : Mask (Blocks m) V → ℝ) (U : (Blocks m → V) → Mask (Blocks m) V → W → ℝ),
      (∑ s, a s^2=1) ∧ (∀ s, a s ≠ 0 → thin q s) ∧
      (∀ l s, Real.sqrt (inner (U l s) (U l s)) = a s) ∧
      ∀ l b, u (L.freeInput e l b) = ∑ s, sign ((masks (Blocks m) V).dot s b) • U l s := by
  obtain ⟨v,p,G,hv,he⟩ := h
  choose t ht hp using fun w => L.path_mask e (p w)
  let a := fun s => Real.sqrt (inner (slice t v s) (slice t v s))
  let x (l : Blocks m → V) := L.freeInput e l 0
  let c (l : Blocks m → V) := fun w => phase (p w) (x l) * v w
  refine ⟨a,fun l s => G.act (slice t (c l) s),?_,?_,?_,?_⟩
  · simp only [a,Real.sq_sqrt (inner_pos _),slice_norm,hv]
  · intro s hs
    by_contra hn
    have ne (w) : t w ≠ s := fun hw => hn (hw ▸ ht w)
    exact hs (by simp [a,inner,slice,ne])
  · intro l s
    rw [G.preserve]
    apply congrArg Real.sqrt
    unfold inner
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : t w = s
    · simp only [slice,ite_eq_left hw,c,mul_mul_mul_comm (phase _ _) (v w),phase_sq,one_mul]
    simp [slice,hw]
  intro l b
  rw [he,← show G.act (∑ s, sign ((masks (Blocks m) V).dot s b) • slice t (c l) s) =
      ∑ s, sign ((masks (Blocks m) V).dot s b) • G.act (slice t (c l) s) by
        rw [map_sum];exact sum_congr rfl fun _ _ => map_smul _ _ _]
  rw [slice_sum]
  apply congrArg G.act
  ext i
  rw [hp,mul_assoc]

theorem Form.correlation (L : Form V) (c : Bit) (r : V) (u v : V → W → ℝ) :
    (∑ b, sign (c + L.dot r b) *
        inner (∑ s, sign (L.dot s b) • u s) (∑ t, sign (L.dot t b) • v t)) =
      (Fintype.card V:ℝ) * ∑ s, sign c * inner (u s) (v (r+s)) := by
  simp only [inner_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have eq (b : V) : sign (c + L.dot r b) *
      (sign (L.dot s b) * inner (u s) (∑ t, sign (L.dot t b) • v t)) =
      ∑ t, (sign (L.dot (r+s) b)*sign (L.dot t b))*(sign c*inner (u s) (v t)) := by
    rw [inner_comm,inner_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun t _ => by rw [sign_add,L.add,sign_add,inner_comm];ring
  simp only [eq]
  rw [sum_comm]
  simp only [← sum_mul,L.ortho,ite_mul,zero_mul]
  simp

theorem Form.correlation_le (L : Form V) (c : Bit) (r : V) (u v : V → W → ℝ) :
    (∑ b, sign (c + L.dot r b) *
        inner (∑ s, sign (L.dot s b) • u s) (∑ t, sign (L.dot t b) • v t)) ≤
      (Fintype.card V:ℝ) * ∑ s, Real.sqrt (inner (u s) (u s)) *
        Real.sqrt (inner (v (r+s)) (v (r+s))) := by
  rw [L.correlation]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (by positivity)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sign,one_mul]
  exact inner_cs _ _

end WeakQueries
