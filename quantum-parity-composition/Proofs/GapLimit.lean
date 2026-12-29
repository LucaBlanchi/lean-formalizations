module
public import Proofs.GapScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The explicit small-error separation by code membership XOR parity. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


open Real Filter Topology

theorem three_tails {q : ℕ → ℕ} (h : Scenario (fun n => 2*(q n:ℝ)-n)) :
    let b := fun n => 2*q n-n
    let a := fun n => n-2*b n
    let r := fun n => q n-b n
    let s := fun n => 2*(q n:ℝ)-n
    (∀ᶠ n in atTop, 0 < a n ∧ a n + 2*b n = n ∧ q n < a n ∧ 2*b n ≤ q n ∧
      r n + b n = q n ∧ 0 < tail (a n) (r n) ∧ tail (a n) (r n) ≤ 1/2 ∧
        16*a n*tail (a n) (q n) ≤ tail (a n) (r n)^2) ∧
    Tendsto (fun n => -log (tail n (q n))/cost s n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => -log (tail (a n) (r n))/cost s n) atTop (𝓝 (1/2)) := by
  intro b a r s
  have e : ∀ᶠ n in atTop, 0 < n ∧ n ≤ 2*q n ∧ 20*q n < 11*n := by
    filter_upwards [h.big.eventually (eventually_gt_atTop 0),
      h.small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)),eventually_gt_atTop 0]
      with n v u t
    rw [div_lt_iff₀ (by positivity)] at u
    exact ⟨t,by exact_mod_cast (show (n:ℝ) ≤ 2*q n by linarith),
      by exact_mod_cast (show 20*(q n:ℝ) < 11*n by linarith)⟩
  have cast (n) (l : 0 < n ∧ n ≤ 2*q n ∧ 20*q n < 11*n) :
      (a n:ℝ) = n - 2*s n ∧ (r n:ℝ) = q n - s n := by
    unfold a r b s
    rw [Nat.cast_sub (by omega : 2*(2*q n-n) ≤ n),Nat.cast_sub (by omega : 2*q n-n ≤ q n),
      Nat.cast_mul,Nat.cast_sub l.2.1]
    push_cast;constructor <;>ring
  have w : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by filter_upwards [e] with n l;exact
      (div_self (by exact_mod_cast l.1.ne' : (n:ℝ) ≠ 0)).symm)
  have f : Tendsto (fun n => (a n:ℝ)/n) atTop (𝓝 1) := by
    have y := w.sub (h.small.const_mul 2)
    rw [mul_zero,sub_zero] at y
    refine y.congr' ?_
    filter_upwards [e] with n l
    rw [(cast n l).1];unfold s;ring
  have g := estimate (a:=fun n => n) (q:=q) (c:=1) h w (by
    filter_upwards [e] with n l
    exact ⟨le_rfl,l.2.1,by omega,by ring⟩)
  have v := estimate (a:=a) (q:=r) (c:=1) h f (by
    filter_upwards [e] with n l
    obtain ⟨z,k⟩ := cast n l
    refine ⟨by unfold a;omega,by unfold a r b;omega,by unfold a r b;omega,?_⟩
    rw [z,k];ring)
  have y := estimate (a:=a) (q:=q) (c:=3) h f (by
    filter_upwards [e] with n l
    refine ⟨by unfold a;omega,by unfold a b;omega,by unfold a b;omega,?_⟩
    rw [(cast n l).1];ring)
  norm_num at g v y
  have z : ∀ᶠ n in atTop, 0 < tail (a n) (r n) ∧ 0 < tail (a n) (q n) := by
    filter_upwards [e] with n l
    unfold a r b
    exact ⟨(log_tail (by omega) (by omega)).1,(log_tail (by omega) (by omega)).1⟩
  refine ⟨?_,g,v⟩
  filter_upwards [thresholds h v y z,z,e] with n t j l
  have b' : a n ≤ n := Nat.sub_le _ _
  have u := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b') (by norm_num : (0:ℝ) ≤ 16)) j.2.le).trans t.2
  unfold a r b at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,j.1,t.1,u⟩

theorem vanishing_gap (q : ℕ → ℕ)
    (p : Tendsto (fun n => (2*(q n:ℝ)-n)/√(n*log n)) atTop atTop)
    (z : Tendsto (fun n => (2*(q n:ℝ)-n)/n) atTop (𝓝 0)) :
    let b := fun n => 2*q n-n
    let a := fun n => n-2*b n
    ∃ E : ∀ n, Finset (Finset (Fin (a n))),
      let f := fun n => xorFn (test (E n)) (parity (Fin (2*b n)))
      (∀ᶠ n in atTop, a n + 2*b n = n ∧ #(E n) ≤ a n ∧ sos (f n) (q n) ∧
        0 < error (f n) (q n) ∧ 0 < tail n (q n) ∧ tail n (q n) < 1) ∧
      Tendsto (fun n => log (error (f n) (q n)) / log (tail n (q n))) atTop (𝓝 2) := by
  intro b a
  let r := fun n => q n-b n
  let s := fun n => 2*(q n:ℝ)-n
  have h : Scenario s := prepare p z
  obtain ⟨a₁,a₂,a₃⟩ := three_tails h
  let v := fun n => tail (a n) (r n)
  let P (n : ℕ) (E : Finset (Finset (Fin (a n)))) :=
    let f := xorFn (test E) (parity (Fin (2*b n)))
    #E ≤ a n ∧ sos f (q n) ∧ v n^2/(8*a n:ℝ)^2 ≤ error f (q n) ∧ error f (q n) ≤ 4*v n^2
  have e : ∀ᶠ n in atTop, ∃ E, P n E := by
    filter_upwards [a₁] with n l
    obtain ⟨d,_,k,t,u,y,w,i⟩ := l
    exact finite_gap d k t u y w i
  let E (n) := Classical.epsilon (P n)
  have u : ∀ᶠ n in atTop, P n (E n) := e.mono fun _ k => Classical.epsilon_spec k
  refine ⟨E,?_⟩
  intro f
  have g := error_exp (p:=v) (a:=a) (u:=fun n => error (f n) (q n)) h a₃ (by
    filter_upwards [u,a₁] with n l t
    exact ⟨t.2.2.2.2.2.1,t.1,Nat.sub_le _ _,l.2.2⟩)
  constructor
  · filter_upwards [u,a₁,h.big.eventually (eventually_gt_atTop 0),
      h.diverge.eventually (eventually_gt_atTop 0),
      a₂.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with n l t b' k y
    have i : 0 < v n := t.2.2.2.2.2.1
    have j : 0 < a n := t.1
    have l' : a n ≤ n := Nat.sub_le _ _
    have r' : q n < n := t.2.2.1.trans_le l'
    have v' : 0 < tail n (q n) :=
      (log_tail (by unfold s at b';exact_mod_cast (show (n:ℝ) ≤ 2*q n by linarith)) r').1
    refine ⟨t.2.1,l.1,l.2.1,lt_of_lt_of_le (by positivity) l.2.2.1,v',?_⟩
    rw [← log_lt_log_iff v' (by norm_num),log_one]
    exact neg_pos.mp ((div_pos_iff_of_pos_right k).mp y)
  have y := g.div a₂ (by norm_num)
  norm_num at y
  refine y.congr' ?_
  filter_upwards [h.diverge.eventually (eventually_gt_atTop 0)] with n k
  rw [Pi.div_apply,div_div_div_cancel_right₀ k.ne',neg_div_neg_eq]

end Code
end ParityComposition
