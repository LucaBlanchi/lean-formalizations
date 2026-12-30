module

public import Proofs.BinaryApproxBuild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}


variable {γ δ C K : ℝ}

theorem loss (hd : 0 < δ) (hg : γ ∈ Set.Icc δ (1-δ))
    (hk : 0 < K) (hu : UpperControl δ 1 C) (hl : LowerControl δ 1 K)
    (F Z : Matrix (Fin m) (Fin n) ℂ) (hm : 0<m) (hn : 0<n) (hγ : (m:ℝ)=γ*n)
    (hf : Approx F Z γ (1525+16*Real.sqrt n)) :
    subframeLoss γ F ≤ K*(C*((1525+16*Real.sqrt n)/δ)) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have ha : (Fintype.card (Fin m):ℝ)=γ*Fintype.card (Fin n) := by simpa
  have h1 := hd.trans_le hg.1
  have h2 := hg.2.trans_lt (sub_lt_self _ hd)
  have h3 := hg.1.trans h2.le
  obtain ⟨e,hb,_⟩ := benchmark_exists h1 h1 h2 zero_lt_one
  have he := unit_rt F (hf.unit hm)
  have hs := stability F h1 h2 h1 zero_lt_one ha he hf.pos hb
  rw [mul_assoc] at hs
  have hp : 0 ≤ mmseGap γ 1 e F := sub_nonneg.mpr (mmse _ h1 h2 h1 zero_lt_one ha
    (scaled_energy F _ zero_le_one he) hb)
  let D := 1525+16*Real.sqrt n
  have hnD : 0 ≤ D := by unfold D;positivity
  have ht := hf.cost.trans (le_div_self hnD hd h3)
  have hc : sqm ((Real.sqrt 1:ℂ) • F - (Real.sqrt (1/γ):ℂ) • Z) ≤ 1/γ * (D/δ) := by
    refine (hf.close hm h1 zero_lt_one).trans ?_
    rw [show 1/γ^2*D = 1/γ*(D/γ) by field_simp]
    gcongr; exact hg.1
  have hh := upper_compare F h1 h2 h1 h2 zero_lt_one ha he Z hf.ortho _ ht hc hb
  rw [one_mul] at hh
  have hu' := hu _ _ _ hg hg ⟨zero_le_one,le_refl 1⟩
  have hl' := hl _ _ _ _ hg hg ⟨by linarith,le_refl 1⟩ hb
  exact hs.trans (mul_le_mul hl' (hh.trans
    (mul_le_mul_of_nonneg_right hu' (div_nonneg hnD hd.le))) (by positivity) hk.le)

theorem frame (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m n : ℕ), 0 < m → 0 < n → (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
      16*Real.sqrt n ≤ δ*n →
      ∃ F : Matrix (Fin m) (Fin n) ℂ, Circuit F (412*(1+Nat.log 2 n)*n) ∧
        BinaryEntries m F ∧ (∀ j, (Fᴴ*F) j j = 1) ∧
        PosDef (F*Fᴴ) ∧ PosSemidef (((2:ℂ)*n/m) • 1 - F*Fᴴ) ∧
        (∃ i j : Fin n, i≠j ∧ ∀ l, F l i = F l j) ∧
        subframeLoss ((m:ℝ)/n) F ≤ B*(1525+16*Real.sqrt n) := by
  obtain ⟨C,K,hc,hk,hu,hl⟩ := controls hd 1
  refine ⟨K*C/δ,by positivity,?_⟩
  intro m n hm hn hg hδ
  obtain ⟨F,Z,hspeed,hf,hb,hrep⟩ := construct hm hn hg hδ
  refine ⟨F,hspeed,hf.sign,hf.unit hm,hf.pos,hb,hrep,?_⟩
  exact (loss hd hg hk hu hl F Z hm hn (div_mul_cancel₀ _ (by positivity)).symm hf).trans_eq
    (by ring)


end Binary

end ManovaMoments
