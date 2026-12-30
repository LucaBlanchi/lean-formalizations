module

public import Proofs.Geo.Growth

/-! Saving more than two thirds of a step in the binary addition-chain estimate. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}
lemma log_three : 4 < 3 * Real.logb 2 3 := by
  have t := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < 2^(4:ℕ) by norm_num) (show (2:ℝ)^(4:ℕ) < 3^(3:ℕ) by norm_num)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at t
  norm_num at t
  exact t

def Steps (n l : ℕ) :=
  ∀ (G : Type) [AddCommGroup G] (g : G), ∃ B, FillsLoop g n B ∧ ∀ ω : Fee, B.fee ω ≤ l

lemma binary_steps (n : ℕ) (p : 1 < n) :
    ∃ l : ℕ, Steps n l ∧ 2+3*(l:ℝ) < 6*Real.logb 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let m := n / 2
    have e : 0 < m := by unfold m;omega
    obtain ⟨l,g,q⟩ : ∃ l, Steps m l ∧
        ((m = 1 ∧ l = 0) ∨ 2+3*(l:ℝ) < 6*Real.logb 2 m) := by
      by_cases h : m = 1
      · rw [h]
        exact ⟨0,fun G _ g => ⟨Batch.empty _,by intro f;simp,fun _ => by simp⟩,.inl ⟨rfl,rfl⟩⟩
      obtain ⟨l,g,q⟩ := ih m (by unfold m;omega) (by omega)
      exact ⟨l,g,.inr q⟩
    have t : Steps (2*m) (l+1) := by
      intro G _ x
      obtain ⟨B,h,u⟩ := g G x
      refine ⟨_,fills_double h,fun ω => ?_⟩
      rw [twiceBlock,Batch.fee_add,Nat.cast_succ]
      exact add_le_add ((B.fee_mono ω _).trans (u ω)) (Batch.fee_point _ _)
    have h := log_double (n:=n) e (by unfold m;omega)
    rcases (show n = 2*m ∨ n = 2*m+1 by unfold m;omega) with a|a
    · refine ⟨l+1,a.symm ▸ t,?_⟩
      rw [Nat.cast_succ]
      rcases q with ⟨u,v⟩|q
      · rw [u] at h;norm_num at h;rw [v];push_cast;linarith
      linarith
    refine ⟨l+1+1,?_,?_⟩
    · intro G _ x
      rw [a]
      obtain ⟨B,j,u⟩ := t G x
      refine ⟨_,fills_add_one j,fun ω => ?_⟩
      rw [Batch.fee_add,Nat.cast_succ]
      exact add_le_add (u ω) (Batch.fee_point _ _)
    rcases q with ⟨u,v⟩|q
    · rw [a,u,v];norm_num;linarith [log_three]
    push_cast;linarith

lemma Steps.blocks {p l : ℕ} (e : Steps p l) {G : Type} [AddCommGroup G] (g : G) (a : ℕ) :
    ∃ B, FillsLoop g (p^a) B ∧ ∀ ω : Fee,
      B.fee ω ≤ l * ∑ i ∈ range a, ω.val ((p:ℤ)^i) := by
  induction a generalizing g with
  | zero => exact ⟨Batch.empty _,by intro f;simp,fun _ => by simp⟩
  | succ a ih =>
    obtain ⟨B,h,u⟩ := e G g
    obtain ⟨C,t,v⟩ := ih (p • g)
    rw [pow_succ]
    refine ⟨_,blocks_comp h t,fun ω => ?_⟩
    rw [Batch.fee_add,sum_range_succ,mul_add,add_comm]
    apply add_le_add (v ω)
    apply (Batch.fee_scale ω B _).trans
    rw [Nat.cast_pow,mul_comm (ω.val _)]
    exact mul_le_mul_of_nonneg_right (u ω) (ω.pos _)

end CyclicBar.Geo
