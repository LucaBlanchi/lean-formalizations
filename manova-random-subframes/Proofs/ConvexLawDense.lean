module

public import Proofs.ConvexLawForms
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable {X : ℕ → (ℝ → ℝ) → ℝ}
def Good (M : ℝ) (X : ℕ → (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) :=
  ContinuousOn f (Set.Icc (0:ℝ) M) ∧ Tendsto (fun n => X n f) atTop (𝓝 0)

structure Family (M : ℝ) (X : ℕ → (ℝ → ℝ) → ℝ) : Prop where
  bounded : ∃ K : ℝ, 0<K ∧ ∀ᶠ n in atTop, Form M K (X n)

variable (H : Family M X)
include H

theorem Family.scale (hf : Good M X f) (c : ℝ) :
    Good M X (fun x => c*f x) := by
  obtain ⟨_,_,he⟩ := H.bounded
  refine ⟨continuousOn_const.mul hf.1,?_⟩
  apply Tendsto.congr' _ (show Tendsto (fun n => c*X n f) atTop (𝓝 0) by simpa using hf.2.const_mul c)
  filter_upwards [he] with n hn
  exact (hn.mul ..).symm

theorem Family.sub (hf : Good M X f) (hg : Good M X g) :
    Good M X (fun x => f x-g x) := by
  obtain ⟨_,_,he⟩ := H.bounded
  refine ⟨hf.1.sub hg.1,?_⟩
  apply Tendsto.congr' _ (show Tendsto (fun n => X n f-X n g) atTop (𝓝 0) by simpa using hf.2.sub hg.2)
  filter_upwards [he] with n hn
  exact (hn.sub hf.1 hg.1).symm

theorem Family.add (hf : Good M X f) (hg : Good M X g) :
    Good M X (fun x => f x+g x) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using H.sub hf (H.scale hg (-1))

theorem Family.close (hf : ContinuousOn f (Set.Icc (0:ℝ) M))
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Good M X g ∧ ∀ x ∈ Set.Icc (0:ℝ) M, |f x-g x| ≤ ε) :
    Good M X f := by
  obtain ⟨C,hC,he⟩ := H.bounded
  refine ⟨hf,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨g,hg,hg'⟩ := h (ε/2/C) (by positivity)
  filter_upwards [he,Metric.tendsto_nhds.mp hg.2 (ε/2) (by positivity)] with n hn ht
  have hd := hn.bound (f:=fun x => f x-g x) (hf.sub hg.1) (show 0 ≤ ε/2/C by positivity) hg'
  rw [hn.sub hf hg.1,mul_div_cancel₀ _ hC.ne'] at hd
  rw [Real.dist_eq,sub_zero] at ht ⊢
  rw [abs_lt] at ht ⊢
  constructor <;> linarith [abs_le.mp hd]

theorem Family.dense (hp : ∀ k : ℕ, Good M X (fun x => x^k))
    (hf : ContinuousOn f (Set.Icc (0:ℝ) M)) : Good M X f := by
  have hh (P : Polynomial ℝ) : Good M X (fun x => P.eval x) := by
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simpa only [Polynomial.eval_add] using H.add ha hb
    | monomial n c => simpa only [Polynomial.eval_monomial] using H.scale (hp n) c
  apply H.close hf
  intro ε he
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 M f hf ε he
  exact ⟨_,hh P,fun x hx => (abs_sub_comm ..).trans_le (hP x hx).le⟩

end ConvexLaw

end ManovaMoments
