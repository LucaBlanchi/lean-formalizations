module

public import Proofs.Branch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A quadratic stopping argument. A minimum sample count protects early
stops, while just one late comparison suffices. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {p v : Vec I} {K m M μ j a ε : ℝ}

def radius (M m : ℝ) := M*(m+1)/8
def potential (K M m μ j a : ℝ) := (a-j*μ)^2+(m+M+1-j)*(K*(1+m))

theorem potential_mean (hp : law p) (h : Accurate p v K m) (M j a : ℝ) :
    let b := ∑ i,p i*(v i-m)
    ∑ i,p i*potential K M m (m+b) (j+1) (a+v i) ≤ potential K M m (m+b) j a := by
  intro b
  let u := a-j*(m+b)
  let r := (m+M+1-(j+1))*(K*(1+m))
  have he (i) : p i*potential K M m (m+b) (j+1) (a+v i) =
      p i*(v i-m)^2 + (2*(u-b))*(p i*(v i-m)) + ((u-b)^2+r)*p i := by
    unfold potential u r;ring
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,hp.2]
  change _ + 2*(u-b)*b + ((u-b)^2+r)*1 ≤ _
  change _ ≤ u^2+(m+M+1-j)*(K*(1+m))
  unfold r
  linarith only [h.2,sq_nonneg b]

theorem potential_ge (hK : 0 ≤ K) (hm : 0 ≤ m) (hj : j ≤ m+M+1) :
    (a-j*μ)^2 ≤ potential K M m μ j a := by
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by positivity))

theorem potential_start (hK : 1 ≤ K) (hm : 0 ≤ m) (hM : 1 ≤ M)
    (h : 256*K ≤ ε*M) :
    2*potential K M m μ 0 0 ≤ ε*(radius M m)^2 := by
  have hp : 0 < M := by linarith
  have hk : 0 < K := by linarith
  have hu : m+M+1 ≤ 2*M*(m+1) := by nlinarith
  unfold potential radius
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ K*(1+m) by positivity),
    mul_le_mul_of_nonneg_right h (show 0 ≤ M*(m+1)^2 by positivity)]

theorem early_stop (hM : 1 ≤ M) (hj : M ≤ j) (hm : j+M < m)
    (hμ : |μ-m| ≤ M/2) (ha : a ≤ j*j) :
    (radius M m)^2 ≤ (a-j*μ)^2 := by
  have h₁ : M*m/2 ≤ j*(m-j) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ m-j-M by linarith),
      mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ m-2*M by linarith)]
  have h₂ : (m-j)/2 ≤ μ-j := by linarith [(abs_le.mp hμ).1]
  have h₃ : radius M m ≤ j*μ-a := by
    unfold radius
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ j by linarith),h₁,ha,
      mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ m-1 by linarith)]
  rw [←neg_sq (a-j*μ),neg_sub]
  have hm₀ : 0 ≤ m := by linarith
  have hM₀ : 0 ≤ M := by linarith
  exact pow_le_pow_left₀ (by unfold radius;positivity) h₃ _

theorem late_stop (hM : 1 ≤ M) (hm : 0 ≤ m) (hj : m+M ≤ j)
    (hμ : |μ-m| ≤ M/2) (ha : j*j ≤ a) :
    (radius M m)^2 ≤ (a-j*μ)^2 := by
  have hp : 0 < M := by linarith
  apply pow_le_pow_left₀ (by unfold radius;positivity)
  have he : M/2 ≤ j-μ := by linarith [(abs_le.mp hμ).2]
  unfold radius
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ j by linarith),ha,
    mul_le_mul_of_nonneg_left (show m+1 ≤ j by linarith) hp.le,show 0 ≤ M*(m+1) by positivity]

theorem bad_branch {x : ℝ} (hx : -1 ≤ x) (hε : 0 < ε)
    (hK : 1 ≤ K) (hm : 0 ≤ m) (hj : j ≤ m+M+1)
    (hb : radius M m ^ 2 ≤ (a-j*μ)^2) :
    radius M m ^ 2 * (1-ε-x) ≤ 2 * potential K M m μ j a := by
  refine le_trans (mul_le_mul_of_nonneg_left (show 1-ε-x ≤ 2 by linarith) (sq_nonneg _)) ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hb.trans (potential_ge (by linarith) hm hj)) (by norm_num)

end DirectProduct.Counting
