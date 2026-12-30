module
public import Proofs.Permutations.Formula
public import Proofs.Models
@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

variable {W : ℕ → Type} [∀ i, Fintype (W i)] (σ : ∀ i, G →* Perm (W i))

/-- The actual projected names admit a lossless finite encoding by
the stage variables. One can choose the encoding for each test. -/
def Counts (π : ∀ p, A → B p) (μ : Set (G → A) → ℝ)
    (σ : ∀ i, G →* Perm (W i)) (p : ℕ) (r : ℝ) : Prop :=
  ∃ (s : ℕ → Stage) (names : (i : ℕ) → Test G → Finset (s i).Name) (D : ℝ),
    (∀ i, Fintype.card (W i) = (s i).sites) ∧
    (∀ i t, (words π μ p t (σ i)).card = (names i t).card) ∧
    Tendsto (fun i => ((s i).sites : ℝ)) atTop atTop ∧
    Tendsto (fun i => ((s i).freeBits : ℝ) / (s i).sites) atTop (𝓝 r) ∧
    (∀ᶠ i in atTop, (s i).checkCost D) ∧
    (∀ t, ∀ᶠ i in atTop, (s i).enough (names i t)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ t, ∀ᶠ i in atTop, (s i).recovers (names i t) δ

theorem computed {p : ℕ} {r : ℝ} (h : Counts π μ σ p r) :
    (⨅ t, limsup (fun i => rate (Fintype.card (W i)) (words π μ p t (σ i)).card) atTop) =
      ↑(r * Real.log 2) := by
  obtain ⟨s,n,D,hN,he,hg,hr,hD,hl,hu⟩ := h
  simp_rw [hN,he]
  apply le_antisymm
  · apply vanish _ _ D
    intro t ht ht' δ hδ
    obtain ⟨u,hu⟩ := hu δ hδ
    have hh := EReal.tendsto_coe.mpr
      ((hr.mul_const (Real.log 2)).add_const (D * t - δ * Real.log t))
    rw [← EReal.coe_add, ← hh.limsup_eq]
    refine (iInf_le _ u).trans (limsup_le_limsup ?_)
    filter_upwards [hu,hD,hg.eventually (eventually_gt_atTop 0)] with i hi hd hn
    exact bound ((s i).high hd hi) hn ht ht'
  · apply le_iInf
    intro u
    have hh := EReal.tendsto_coe.mpr
      ((hr.mul_const (Real.log 2)).sub (hg.const_div_atTop (Real.log 2)))
    rw [sub_zero] at hh
    rw [← hh.limsup_eq]
    exact limsup_le_limsup ((hl u).mono fun i hi => lower_bound ((s i).low hi))

theorem rate_formula [∀ i, Nonempty (W i)] (hc : Compatible π d)
    (r : ℕ → ℝ) (hh : ∀ p, Counts π μ σ p (r p)) :
    entropy π d μ σ = ⨆ p, ((r p * Real.log 2 : ℝ) : EReal) := by
  rw [formula hc]
  exact iSup_congr fun p => computed σ (hh p)


end Names

end SoficEntropy.Permutations
