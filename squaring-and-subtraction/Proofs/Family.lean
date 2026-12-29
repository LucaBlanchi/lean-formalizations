module

public import Proofs.TowerFamily
public import Proofs.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Induction over exceptional gates, allowing any finite number of past references. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {I : Type} {r M u v : I → ℕ} {x y w : I → ℤ} {R : Subring (I → ℤ)} {a : I → ℕ → ℤ} {t : I → ℕ}


def reg (a : I → ℕ → ℤ) (u : I → ℕ) := fun i => a i (u i)
def maxReg (a : I → ℕ → ℤ) (u : I → ℕ) := fun i => peak (a i) (u i)

theorem Regular.gate (h : Regular r M R) (hx : x∈R) (hy : y∈R)
    (e : ∀ i, w i = x i + y i ∨ w i = x i * y i ∨ w i = x i - y i) : w ∈ R := by
  let z := fun i => if w i=x i*y i then x i*y i else x i-y i
  have hz : z∈R := h.select (R.mul_mem hx hy) (R.sub_mem hx hy) (by intro i;unfold z;split <;> simp)
  apply h.select (R.add_mem hx hy) hz
  intro i
  rcases e i with h|h|h
  · exact Or.inl h
  · right;unfold z;rw [ite_eq_left h];exact h
  right;unfold z;split <;> assumption

theorem Regular.signed (h : Regular r M R) (hx : x∈R) (hy : y∈R)
    (e : ∀ i, w i=x i ∨ mag w i=mag y i) : w∈R := by
  let z := fun i => if w i=y i then y i else -y i
  have hz : z∈R := h.select hy (R.neg_mem hy) (by intro i;unfold z;split <;> simp)
  apply h.select hx hz
  intro i
  rcases e i with h|h
  · exact .inl h
  right;unfold mag at h;unfold z;split <;> omega

theorem registers (ha : ∀ i,Program (a i) (t i)) (f : ℕ)
    (hf : ∀ i,errors (a i) (t i) ≤ f) (L : List (I → ℕ)) (hl : ∀ u ∈ L,u ≤ t) :
    ∃ R : Subring (I → ℤ), Regular t (maxReg a t) R ∧ ∀ u ∈ L,reg a u ∈ R := by
  induction f generalizing L t with
  | zero =>
    have ht (i) := (ha i).empty (hf i)
    have hm : maxReg a t = fun _ => 2 := by ext i;simp [maxReg,peak,high,mag,ht,(ha i).1]
    rw [hm]
    refine ⟨_,initial t,?_⟩
    intro u hu
    have e : reg a u = 1 := by
      ext i
      have hh : u i = 0 := Nat.eq_zero_of_le_zero ((hl u hu i).trans_eq (ht i))
      simp [reg,hh,(ha i).1]
    rw [e];exact (bounded I).one_mem
  | succ f ih =>
    choose k hk he hs using fun i => cut (hf i)
    let p : I → ℕ := fun i => k i-1
    have hp : p ≤ t := fun i => (Nat.sub_le _ _).trans (hk i)
    choose j hj l hl' eo using fun i => (ha i).operands (hk i)
    let a₁ (u : I → ℕ) := fun i => min (u i) (p i)
    obtain ⟨R,H,old⟩ := ih (fun i => (ha i).take (hp i)) he (j::l::L.map a₁) (by
      intro u hu; simp only [List.mem_cons,List.mem_map] at hu
      rcases hu with rfl|rfl|⟨w,_,rfl⟩
      · exact hj
      · exact hl'
      exact fun _ => min_le_right _ _)
    have hreg : reg a k ∈ R := H.gate (old j (by simp)) (old l (by simp)) eo
    have hnew : Regular k (maxReg a k) R := by
      refine (H.mono (show p ≤ k from fun _ => Nat.sub_le _ _)).rebase (fun i => ?_) (H.select H.base (H.abs hreg) ?_)
      · unfold maxReg p;rw [new_peak _ (k i)];exact le_max_left _ _
      intro i
      unfold lift maxReg p mag reg;rw [new_peak _ (k i)]
      rcases le_total (peak (a i) (k i-1)) (mag (a i) (k i)) with h|h
      · right;rw [max_eq_right h];rfl
      left;rw [max_eq_left h]
    let a₂ (u : I → ℕ) := fun i => u i-k i
    obtain ⟨T,ht,G,ht'⟩ := multiple hnew (a₂ t) (L.map a₂) (by
      intro u hu;obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
      exact fun i => Nat.sub_le_sub_right (hl w hw i) _)
    have hu : k+a₂ t=t := by ext i; exact Nat.add_sub_of_le (hk i)
    rw [hu] at G
    have hm : maxReg a t = tall (maxReg a k) (a₂ t) := funext fun i => (finish_run (hk i) (hs i)).1
    rw [hm]
    refine ⟨T,G,?_⟩
    intro u hu
    have hy : reg a (a₁ u) ∈ T := ht (old _ (by simp;exact Or.inr (Or.inr ⟨u,hu,rfl⟩)))
    have hz : reg a (fun i => min (u i) (k i)) ∈ T := by
      apply G.select hy (ht hreg)
      intro i
      by_cases h : u i < k i
      · left;unfold reg a₁ p;dsimp;rw [min_eq_left h.le,min_eq_left (show u i ≤ k i-1 by omega)]
      right;unfold reg;dsimp;rw [min_eq_right (by omega : k i ≤ u i)]
    apply G.signed hz (ht' (a₂ u) (List.mem_map.mpr ⟨u,hu,rfl⟩))
    intro i
    rcases le_or_gt (u i) (k i) with h|h
    · left;simp [reg,min_eq_left h]
    right
    have hg := finish_run h.le (fun l h₁ h₂ => hs i l h₁ (h₂.trans_le (hl u hu i)))
    rw [mag_lift]
    exact (hg.2 h).trans hg.1

end AMC.Simulation
