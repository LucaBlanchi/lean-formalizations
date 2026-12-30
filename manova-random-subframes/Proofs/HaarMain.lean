module

public import Proofs.HaarDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

theorem distortion (γ p δ : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) γ)
    (hd : 0 ≤ δ) (ht : Sampling.threshold γ p < δ) :
    ∃ c : ℝ, 0<c ∧ ∀ m n k : ℕ → ℕ, (∀ i, 0 < m i) → (∀ i, m i ≤ n i) → (∀ i, k i ≤ n i) →
      Tendsto n atTop atTop → Tendsto (fun i => (m i:ℝ)/n i) atTop (𝓝 γ) →
      Tendsto (fun i => (k i:ℝ)/n i) atTop (𝓝 p) →
      ∃ F : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℂ,
        (∀ i, PosDef (F i*(F i)ᴴ) ∧ (∀ j, ((F i)ᴴ*F i) j j=1) ∧ (∀ j l, (F i j l).im=0)) ∧
        Tendsto (fun i => subframeLoss ((m i:ℝ)/n i) (F i)/n i) atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, Sampling.chance ((k i:ℝ)/n i) (some (k i)) (Sampling.success (F i) δ)ᶜ
          ≤ Real.exp (-c*n i) := by
  obtain ⟨c,hc,hw⟩ := uniform ⟨hg.1,hg.2,hp.1,hp.2.trans hg.2⟩ hp.2 hd ht
  refine ⟨c,hc,?_⟩
  intro m n k hm hmn hk hn hr hs
  have hn' (i) := (hm i).trans_le (hmn i)
  apply diagonalize (X:=fun i => Matrix (Fin (m i)) (Fin (n i)) ℂ)
    (fun _ F => PosDef (F*Fᴴ) ∧ (∀ j, (Fᴴ*F) j j=1) ∧ (∀ j l, (F j l).im=0))
    (fun i F => Sampling.chance ((k i:ℝ)/n i) (some (k i)) (Sampling.success F δ)ᶜ ≤ Real.exp (-c*n i))
    (fun i F => subframeLoss ((m i:ℝ)/n i) F/n i)
  · intro i
    let : Nonempty (Fin (m i)) := ⟨⟨0,hm i⟩⟩
    obtain ⟨Z,hz,he,_⟩ := real_rows (m i) (n i) (hn' i) (hmn i)
    obtain ⟨F,hF⟩ := normalization Z hz he
    exact ⟨F,hF.pos,hF.unit,hF.real⟩
  · intro i F
    exact div_nonneg (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _))) (Nat.cast_nonneg _)
  intro t ht'
  obtain ⟨η,hη,h⟩ := hw t ht'
  filter_upwards [hn.eventually h,Metric.tendsto_nhds.mp hr η hη,
    hs.eventually (gt_mem_nhds (show p<p+η by linarith))] with i hi hi' hi''
  rw [Real.dist_eq] at hi'
  obtain ⟨F,hF,hf,hR,hD,hP⟩ := hi _ _ (hm i) (hmn i) (hk i) hi'.le hi''.le
  exact ⟨F,⟨hF,hf,hR⟩,(div_le_iff₀ (by exact_mod_cast hn' i : (0:ℝ)<n i)).mpr hD,hP⟩


end Haar

end ManovaMoments
