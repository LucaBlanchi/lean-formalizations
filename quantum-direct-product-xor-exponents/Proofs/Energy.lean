module

public import Proofs.Device
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Positive weighting of a transfer system gives a dimension-free estimate
from its sequence of physically attainable impulse responses. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X] {z : ℝ} {enc : X → Cube A}
    {p : Vec X} {R : X → Y → Prop} (T : Transfer enc Y z)

def Transfer.energy (p : Vec X) (R : X → Y → Prop) (a : X → Vec T.Port) :=
  ∑ x,p x * marks R x T.o (T.terminal (a x))

theorem Transfer.energy_le (hp : law p) (R : X → Y → Prop) (a : X → Vec T.Port) :
    T.energy p R a ≤ ∑ x,p x * dot (a x) (a x) := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp.1 _)
  rw [port_dot,loss,dot_join]
  refine le_add_of_nonneg_of_le (dot_nonneg _) (le_add_of_nonneg_of_le (dot_nonneg _) ?_)
  refine sum_le_sum fun i _ => ?_
  split
  · rw [sq]
  exact mul_self_nonneg _

theorem scalar_step (x y b s : ℝ) (hs : 0 ≤ s) :
    (1-s) * (x + (s*b)*y)^2 ≤ x^2 + ((1-s)*s*b^2)*y^2 := by
  nlinarith only [mul_nonneg hs (sq_nonneg (x - (1-s)*b*y))]

theorem Transfer.energy_step {b s : ℝ} (hp : law p) (R : X → Y → Prop)
    (hs : 0 ≤ s) (hz : z = s*b) (u v : X → Vec T.Port) :
    (1-s)*T.energy p R (fun x => u x + z • v x) ≤ T.energy p R u +
      (1-s)*s*b^2*T.energy p R v := by
  unfold energy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm _ (p x),mul_left_comm _ (p x),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp.1 _)
  unfold marks
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · change (1-s) * (T.terminal (u x) i + z*T.terminal (v x) i)^2 ≤ _
    have aux := scalar_step (T.terminal (u x) i) (T.terminal (v x) i) b s hs
    rw [← hz] at aux
    exact aux
  simp

theorem Transfer.terminal_reach (G : Gate T.Port) (k : ℕ) :
    Reach enc k (fun x => T.terminal (T.impulse G k x)) := by
  let d (x : X) := Sum.elim (T.memory (T.impulse G k x))
    (fun i : Unit => T.impulse G k x (.inl i))
  refine (T.impulse_reach G k).project _ d ?_
  intro x y
  rw [port_dot,loss,loss,dot_join]
  unfold d
  rw [dot_join]
  ring

theorem bounded_iteration {f : ℕ → ℝ} {b s : ℝ} (h : BddAbove (Set.range f))
    (hs : 0 ≤ s) (hs' : s < 1)
    (hi : ∀ i,(1-s)*f i ≤ b + (1-s)*s*f (i+1)) :
    (1-s)^2 * f 0 ≤ b := by
  let M := sSup (Set.range f)
  have he (i : ℕ) : f i ≤ M := le_csSup h (Set.mem_range_self i)
  have hh : M ≤ (b + (1-s)*s*M)/(1-s) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i,rfl⟩
    rw [le_div_iff₀' (by linarith : 0 < 1-s)]
    exact (hi i).trans (by gcongr; exact he _)
  rw [le_div_iff₀' (by linarith : 0 < 1-s)] at hh
  refine le_trans (mul_le_mul_of_nonneg_left (he 0) (sq_nonneg _)) ?_
  linarith

variable {n : ℕ} {b s d : ℝ}

theorem Transfer.score_discount [Nonempty Y]
    (S : Transfer (codes enc n) (Word Y n) z) (hp : law p)
    (hb0 : 0 ≤ b) (hb : b ≤ 1) (hs : 0 ≤ s) (hs' : s < 1) (hz : z = s*b)
    (h : ∀ j f, Search enc R n j f → (b^2)^j * payoff p f ≤ d) :
    (1-s)^2 * S.score (rights R n) (masses p n) ≤ d := by
  obtain ⟨G,hG⟩ := S.matching
  let E := S.energy (masses p n) (rights R n)
  let f (j : ℕ) := (b^2)^j * E (S.response G j)
  have hm := masses_law hp n
  have hh : 0 ≤ b^2 := sq_nonneg _
  have bound : BddAbove (Set.range f) := by
    refine ⟨∑ x,masses p n x * dot (S.state x) (S.state x),?_⟩
    rintro _ ⟨i,rfl⟩
    change (b^2)^i * S.energy _ _ _ ≤ _
    refine le_trans (mul_le_mul_of_nonneg_left (S.energy_le hm _ _) (by positivity)) ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    refine le_trans (mul_le_of_le_one_left (mul_nonneg (hm.1 _) (dot_nonneg _))
      (pow_le_one₀ hh ?_)) (mul_le_mul_of_nonneg_left (S.path_bound _ _ _ _) (hm.1 _))
    exact pow_le_one₀ (by linarith) hb
  have hi (i : ℕ) : (1-s)*f i ≤ d + (1-s)*s*f (i+1) := by
    obtain ⟨g,hg,hge⟩ := (S.terminal_reach G i).search R S.o
    have hu : (b^2)^i * E (S.impulse G i) ≤ d :=
      (mul_le_mul_of_nonneg_left (payoff_mono hp hge) (by positivity)).trans (h i _ hg)
    have hstep := S.energy_step hm (rights R n) hs hz (S.impulse G i) (S.response G (i+1))
    rw [← funext (S.expansion G hG i)] at hstep
    unfold f E
    rw [pow_succ (b^2) i]
    unfold E at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hstep (pow_nonneg hh i)]
  have he := bounded_iteration bound hs hs' hi
  unfold f at he
  rw [pow_zero,one_mul] at he
  exact he

end DirectProduct
