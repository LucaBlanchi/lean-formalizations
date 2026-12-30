module

public import Proofs.HaarConstruct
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

variable {δ : ℝ}

theorem uniform (hi : Interior γ p) (hp : p < γ) (hd : 0 ≤ δ)
    (ht : Sampling.threshold γ p < δ) :
    ∃ c : ℝ, 0<c ∧ ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m k : ℕ, 0 < m → m ≤ n → k ≤ n → |(m:ℝ)/n-γ| ≤ η → (k:ℝ)/n ≤ p+η →
      ∃ F : Matrix (Fin m) (Fin n) ℂ, PosDef (F*Fᴴ) ∧ (∀ i, (Fᴴ*F) i i=1) ∧
        (∀ i j, (F i j).im=0) ∧ subframeLoss ((m:ℝ)/n) F ≤ t*n ∧
        Sampling.chance ((k:ℝ)/n) (some k) (Sampling.success F δ)ᶜ ≤ Real.exp (-c*n) := by
  obtain ⟨r,a,b,hr,hr',hh,hl,hu⟩ := guard hi hp hd ht
  obtain ⟨c,hc,hw⟩ := choose ⟨hi.hg,hi.hr⟩ hh
  let d := min γ (1-γ)/2
  have hd' : 0 < d := half_pos (lt_min hi.hg (sub_pos.mpr hi.hr))
  obtain ⟨C,K,hC,hK,hU,hL⟩ := controls hd' 1
  refine ⟨c,hc,?_⟩
  intro t ht'
  obtain ⟨ε,hε,hε',hε'',hbnd⟩ := error_small hd' hC hK hr ht'
  obtain ⟨η,hη,hw'⟩ := hw ε hε
  refine ⟨min η ε,lt_min hη hε,?_⟩
  filter_upwards [hw'] with n hn
  intro m k hm hmn hk hg hq
  have hn' := hm.trans_le hmn
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn'
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨B,hB⟩ := target_exists e hmn
  have hq' := (div_le_iff₀ hn₀).mp (hq.trans (add_le_add_right (min_le_left η ε) _))
  have hg' := hg.trans (min_le_right η ε)
  have he : |(finrank ℝ B:ℝ)-γ*n| ≤ η*n := by
    have hh' := mul_le_mul_of_nonneg_right (hg.trans (min_le_left η ε)) hn₀.le
    rw [←abs_of_pos hn₀,←abs_mul,abs_of_pos hn₀,sub_mul,div_mul_cancel₀ _ hn₀.ne'] at hh'
    rwa [hB]
  obtain ⟨T,hT⟩ := hn (coords e) B k finrank_euclideanSpace_fin
    (fun I => (coords_dim e I).le) hk hq' he
  have hm' : (m:ℝ)/n ∈ Set.Icc d (1-d) := by
    have hg₁ := abs_le.mp (hg'.trans hε'')
    unfold d at *
    constructor <;> linarith [min_le_left γ (1-γ),min_le_right γ (1-γ)]
  obtain ⟨F,hF,hf,hrf,hD,hP⟩ := construct hT hd hl hu hε' hr' hd' hK hU hL hm hn' hmn hB hm' hg'
  exact ⟨F,hF,hf,hrf,hD.trans (hbnd n),hP⟩


end Haar

end ManovaMoments
