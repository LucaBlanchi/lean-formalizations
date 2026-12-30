module

public import Proofs.Geo.Extend

/-! Efficient two-dimensional fillings built from binary addition chains. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G : Type} [AddCommGroup G]

def FillsLoop (g : G) (n : ℕ) (B : Batch (G × G)) :=
  ∀ f : G → ℤ, B.apply (fun y => f y.1 + f y.2 - f (y.1+y.2)) = (n:ℤ)*f g - f (n • g)

def twiceBlock (B : Batch (G × G)) (x : G) :=
  (B.scale 2).add (Batch.point (x,x))

lemma fills_double {g : G} {n : ℕ} {B : Batch (G × G)} (h : FillsLoop g n B) :
    FillsLoop g (2*n) (twiceBlock B (n • g)) := by
  intro f
  simp only [twiceBlock,Batch.apply_add,Batch.apply_scale,Batch.apply_point,h f,Nat.cast_mul,
    Nat.cast_ofNat,mul_smul,two_smul]
  ring

lemma fills_add_one {g : G} {n : ℕ} {B : Batch (G × G)} (h : FillsLoop g n B) :
    FillsLoop g (n+1) (B.add (Batch.point (n • g,g))) := by
  intro f
  simp only [Batch.apply_add,Batch.apply_point,h f,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  ring

lemma log_double {m n : ℕ} (p : 0 < m) (q : 2*m ≤ n) :
    Real.logb 2 m + 1 ≤ Real.logb 2 n := by
  have t := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < 2*m by positivity) (show (2:ℝ)*m ≤ n by exact_mod_cast q)
  rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_self_eq_one (by norm_num)] at t
  rwa [add_comm]

lemma binary_blocks (g : G) (n : ℕ) (p : 0 < n) :
    ∃ B, FillsLoop g n B ∧ ∀ ω : Fee, B.fee ω ≤ 2 * Real.logb 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases q : n = 1
    · subst n
      exact ⟨Batch.empty _,by intro f;simp,fun _ => by simp⟩
    let m := n / 2
    have e : 0 < m := by unfold m;omega
    obtain ⟨B,h,u⟩ := ih m (by unfold m;omega) e
    have t := fills_double h
    have b (ω : Fee) : (twiceBlock B (m • g)).fee ω ≤ 2 * Real.logb 2 m + 1 := by
      rw [twiceBlock,Batch.fee_add]
      exact add_le_add ((B.fee_mono ω _).trans (u ω)) (Batch.fee_point _ _)
    have l := log_double (n:=n) e (by unfold m;omega)
    rcases (show n = 2*m ∨ n = 2*m+1 by unfold m;omega) with a|a
    · rw [a] at l ⊢
      exact ⟨_,t,fun ω => by linarith [b ω]⟩
    rw [a] at l ⊢
    refine ⟨_,fills_add_one t,fun ω => ?_⟩
    rw [Batch.fee_add]
    linarith [b ω,Batch.fee_point ω ((2*m) • g,g)]

lemma blocks_comp {g : G} {m n : ℕ} {B C : Batch (G × G)}
    (h : FillsLoop g n B) (t : FillsLoop (n • g) m C) :
    FillsLoop g (m*n) ((B.scale m).add C) := by
  intro f
  simp only [Batch.apply_add,Batch.apply_scale,h f,t f,Nat.cast_mul,mul_smul]
  ring

lemma power_blocks (g : G) (p : ℕ) (hp : 0 < p) (a : ℕ) :
    ∃ B, FillsLoop g (p^a) B ∧ ∀ ω : Fee,
      B.fee ω ≤ (2 * Real.logb 2 p) * ∑ i ∈ range a, ω.val ((p:ℤ)^i) := by
  induction a generalizing g with
  | zero => exact ⟨Batch.empty _,by intro f;simp,fun _ => by simp⟩
  | succ a ih =>
    obtain ⟨B,h,u⟩ := binary_blocks g p hp
    obtain ⟨C,t,v⟩ := ih (p • g)
    rw [pow_succ]
    refine ⟨_,blocks_comp h t,fun ω => ?_⟩
    rw [Batch.fee_add,sum_range_succ,mul_add,add_comm]
    apply add_le_add (v ω)
    apply (Batch.fee_scale ω B _).trans
    rw [Nat.cast_pow,mul_comm (ω.val _)]
    exact mul_le_mul_of_nonneg_right (u ω) (ω.pos _)

end CyclicBar.Geo
