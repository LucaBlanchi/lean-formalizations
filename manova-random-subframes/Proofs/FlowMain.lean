module

public import Proofs.FlowSafeReal
public import Proofs.FlowSafeDisk
public import Proofs.FlowRealRoot
public import Proofs.FlowVariance
public import Proofs.FlowSandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

theorem estimates (R a : ℝ) (hR : 0 ≤ R) (ha : a<1) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Mat I) (γ p : ℝ) (u e : ℂ),
      Pᴴ=P → P*P=P → 0<γ → γ<1 → 0 ≤ p → Law γ p u e →
      ((p ≤ a ∧ ∃ v y : ℝ, v ∈ Set.Icc (0:ℝ) R ∧ y ∈ Set.Icc (0:ℝ) 1 ∧ u=v ∧ e=y) ∨
       (p ≤ 1/2 ∧ ‖u‖≤1/32 ∧ ‖e‖≤2)) →
      (∀ b, IsUnit (base P u b)) ∧
      E p (fun b => loss (Y P u b) e b) ≤ K * reference P γ ∧
      reference P γ ≤ K * E p (fun b => loss (Y P u b) e b) ∧
      E p (fun b => variance (Y P u b) e b) ≤
        K * (diagCost P γ + p*‖u‖^2 * reference P γ) := by
  let c := R+2
  let d := max a (1/2)
  have hc : 2 ≤ c := le_add_of_nonneg_left hR
  have hd : d<1 := max_lt ha (by norm_num)
  refine ⟨constant c d,constant_pos (by linarith) hd,?_⟩
  intro I _ _ P γ p u e hs hi hg hg' hp hl h
  have hf : Projection P := ⟨hs,hi⟩
  have hpa : p ≤ d := h.elim (fun h => le_max_of_le_left h.1) (fun h => le_max_of_le_right h.1)
  have hq := hpa.trans_lt hd
  have hp' : Density p := ⟨hp,hq.le⟩
  have hh : Safe c γ p u e (step p u e) ∧ ∀ b, IsUnit (base P u b) := by
    rcases h with ⟨_,v,y,hv,hy,rfl,rfl⟩|⟨_,hu,he⟩
    · exact ⟨positive hg hg' hp' hq hv.1 hy hl hc (by unfold c;linarith [hv.2]),real_unit hf hv.1⟩
    exact ⟨disk hg hg' hp' hq hu he hl hc,disk_unit hf hu⟩
  exact ⟨hh.2,hh.1.upper hf hh.2 hpa hd,hh.1.lower hf hh.2 hpa hd,
    hh.1.diagonal hf hh.2 hpa hd⟩

theorem positive_lower (R a δ : ℝ) (hd : 0 < δ) (ha : a<1) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Mat I) (γ p v y : ℝ),
      Pᴴ=P → P*P=P → p ∈ Set.Icc δ a → v ∈ Set.Icc δ R → y ∈ Set.Icc (0:ℝ) 1 →
      Law γ p v y → reference P γ ≤ K * E p (fun b => variance (Y P v b) y b) := by
  obtain ⟨k,hk,h⟩ := total_bound hd ha R
  refine ⟨k,hk,?_⟩
  intro I _ _ P γ p v y hs hi hp hv hy hl
  exact real_lower ⟨hs,hi⟩ (hd.trans_le hp.1) (hp.2.trans_lt ha) (hd.trans_le hv.1) hy hl
    (h p hp v hv y hy)

end Flow

end ManovaMoments
