module

public import Proofs.Amplitudes
public import Proofs.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The leading zero coefficients of a signed transfer must be removed
before estimating its discounted power series at the boundary. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Transfer
open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X] {z : ℝ} {enc : X → Cube A}
    (T : Transfer enc Y z)

def projection (τ : Vec X) (v : X → Vec T.Port) : Vec T.Out :=
  moment τ (fun x => T.terminal (v x))

def power (τ : Vec X) (v : X → Vec T.Port) :=
  dot (T.projection τ v) (T.projection τ v)

theorem power_bound (τ : Vec X) (v : X → Vec T.Port) :
    T.power τ v ≤ dot τ τ * ∑ x,dot (v x) (v x) := by
  let w (x) := T.terminal (v x)
  have he (i : T.Out) := dot_bound τ (fun x => w x i)
  have ht := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [← mul_sum] at ht
  simp only [sq] at ht
  refine le_trans ht (mul_le_mul_of_nonneg_left ?_ (dot_nonneg _))
  simp only [dot]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  change dot (w x) (w x) ≤ dot (v x) (v x)
  rw [port_dot,loss,dot_join]
  exact le_add_of_nonneg_of_le (dot_nonneg _) (le_add_of_nonneg_left (dot_nonneg _))

theorem project_add (τ : Vec X) (v w : X → Vec T.Port) :
    T.projection τ (fun x => v x + z • w x) = T.projection τ v + z • T.projection τ w := by
  ext i
  simp [projection,moment,dot,terminal,mul_add,sum_add_distrib,mul_sum,mul_left_comm _ z]

theorem power_step (τ : Vec X) (v w : X → Vec T.Port) {s b : ℝ} (hs : 0 ≤ s) (hz : z = s*b) :
    (1-s) * T.power τ (fun x => v x + z • w x) ≤ T.power τ v + (1-s)*s*b^2 * T.power τ w := by
  unfold power
  rw [project_add]
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sq]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hu := scalar_step (T.projection τ v i) (T.projection τ w i) b s hs
  rw [← hz] at hu
  exact hu

theorem delayed (τ : Vec X) (G : Gate T.Port) (hG : ∀ x,G.act (T.startPlus x) = T.state x)
    (d : ℕ) (h : ∀ i : ℕ, i < d → T.power τ (T.impulse G i) = 0) :
    coherent τ (gram T.u) = (z^2)^d * T.power τ (T.response G d) := by
  induction d with
  | zero => rw [moment_sq,pow_zero,one_mul];rfl
  | succ d ih =>
    have he : T.projection τ (T.impulse G d) = 0 := by
      by_contra hn
      exact dot_ne hn (h d (by omega))
    have step : T.projection τ (T.response G d) = z • T.projection τ (T.response G (d+1)) := by
      rw [funext (T.expansion G hG d),project_add,he,zero_add]
    rw [ih (fun _ hi => h _ (by omega)),pow_succ (z^2) d,mul_assoc]
    congr 1
    unfold power
    rw [step,dot_scale,dot_comm,dot_scale,sq,mul_assoc]

variable {n d : ℕ} {b s k : ℝ}

theorem project_discount (S : Transfer (codes enc n) Y z) (τ : Vec X)
    (hb0 : 0 ≤ b) (hb : b ≤ 1) (hs : 0 ≤ s) (hs' : s < 1) (hz : z = s*b)
    (h0 : ∀ t : ℕ,t < d → ∀ f,Transition enc n t f → payoff τ f = 0)
    (h : ∀ t f, Transition enc n (d+t) f → (b^2)^t * (payoff τ f)^2 ≤ k) :
    (1-s)^2 * coherent (masses τ n) (gram S.u) ≤ (z^2)^d*k := by
  obtain ⟨G,hG⟩ := S.matching
  let m := masses τ n
  let f (i : ℕ) := (b^2)^i * S.power m (S.response G (d+i))
  have pre (i : ℕ) (hi : i < d) : S.power m (S.impulse G i) = 0 := by
    obtain ⟨g,hg,he⟩ := (S.terminal_reach G i).transition τ
    rw [h0 i hi g hg,moment_sq,zero_pow (by decide : 2 ≠ 0)] at he
    exact he.symm
  have bound : BddAbove (Set.range f) := by
    refine ⟨dot m m * ∑ x,dot (S.state x) (S.state x),?_⟩
    rintro _ ⟨i,rfl⟩
    refine le_trans (mul_le_of_le_one_left (dot_nonneg _)
      (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hb0 hb))) ?_
    refine le_trans (S.power_bound m _) (mul_le_mul_of_nonneg_left ?_ (dot_nonneg _))
    exact sum_le_sum fun _ _ => S.path_bound G S.state _ _
  have hi (i : ℕ) : (1-s)*f i ≤ k + (1-s)*s*f (i+1) := by
    obtain ⟨g,hg,he⟩ := (S.terminal_reach G (d+i)).transition τ
    have hu := h i g hg
    rw [he,moment_sq] at hu
    change (b^2)^i * S.power m (S.impulse G (d+i)) ≤ k at hu
    have hstep := S.power_step m (S.impulse G (d+i)) (S.response G (d+i+1)) hs hz
    rw [← funext (S.expansion G hG (d+i))] at hstep
    unfold f
    rw [pow_succ (b^2) i,← add_assoc d i 1]
    linarith only [hu,mul_le_mul_of_nonneg_left hstep (pow_nonneg (sq_nonneg b) i)]
  have he := bounded_iteration bound hs hs' hi
  unfold f at he
  rw [pow_zero,one_mul,add_zero] at he
  rw [S.delayed m G hG d pre,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end DirectProduct.Transfer
