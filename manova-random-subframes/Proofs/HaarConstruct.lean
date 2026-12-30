module

public import Proofs.HaarChance
public import Proofs.HaarLoss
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

variable {m n k : ℕ} {δ ε C K : ℝ} {e : OrthonormalBasis (Fin n) ℝ E} {T : Rot E}

theorem construct (h : Good (coords e) B γ ε a b c k T)
    (hd : 0 ≤ δ) (hl : (1-δ)*γ+(1+δ)*r ≤ a) (hu : b ≤ (1+δ)*(γ-r)) (hr : ε ≤ r) (hr' : r<γ)
    (hd' : 0 < d) (hk : 0 < K) (hu' : UpperControl d 1 C) (hl' : LowerControl d 1 K)
    (hm : 0<m) (hn : 0<n) (hmn : m ≤ n) (hb : finrank ℝ B=m)
    (hg : (m:ℝ)/n ∈ Set.Icc d (1-d)) (hγ : |(m:ℝ)/n-γ| ≤ ε) :
    ∃ F : Matrix (Fin m) (Fin n) ℂ, PosDef (F*Fᴴ) ∧ (∀ i, (Fᴴ*F) i i=1) ∧
      (∀ i j, (F i j).im=0) ∧ subframeLoss ((m:ℝ)/n) F ≤ K*(C*((8*ε^2*n)/d)) ∧
      Sampling.chance ((k:ℝ)/n) (some k) (Sampling.success F δ)ᶜ ≤ Real.exp (-c*n) := by
  subst m
  let : Nonempty (Fin (finrank ℝ B)) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨F,hF⟩ := normalization (raw e B T) (raw_ortho e B T) (fun _ _ => Complex.ofReal_im _)
  exact ⟨F,hF.pos,hF.unit,hF.real,
    loss hd' hg hk hu' hl' F _ hm hn (div_mul_cancel₀ _ (by positivity)).symm hF
      (by positivity) (raw_cost h hγ hmn),chance h hF hd hl hu hr hr' _⟩

theorem error_small (hd : 0 < d) (hc : 0 < C) (hk : 0 < K) (hr : 0 < r)
    (ht : 0 < t) : ∃ ε : ℝ, 0<ε ∧ ε ≤ r ∧ ε ≤ d ∧
      ∀ n : ℕ, K*(C*((8*ε^2*n)/d)) ≤ t*n := by
  let B := K*C*8/d
  have hb : 0<B := by unfold B;positivity
  let ε := min r (min d (Real.sqrt (t/B)))
  have he : 0<ε := lt_min hr (lt_min hd (by positivity))
  obtain ⟨he',he''⟩ := le_min_iff.mp (le_refl ε)
  obtain ⟨hx,hy⟩ := le_min_iff.mp he''
  refine ⟨ε,he,he',hx,fun n => ?_⟩
  have hh := pow_le_pow_left₀ he.le hy 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ hb] at hh
  exact le_trans (le_of_eq (show _ = ε^2*B*n by unfold B;ring))
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))


end Haar

end ManovaMoments
