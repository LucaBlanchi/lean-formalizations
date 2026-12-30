module

public import Proofs.BinaryLoss
public import Proofs.Fixed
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


variable {δ R : ℝ}

theorem rates (hd : 0 < δ) (hR : 0 < R) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ (m n : ℕ), 0 < m → 0 < n → (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
      16*Real.sqrt n ≤ δ*n →
      ∃ F : Matrix (Fin m) (Fin n) ℂ,
      let γ := (m:ℝ)/n
      Circuit F (412*(1+Nat.log 2 n)*n) ∧ Circuit Fᴴ (412*(1+Nat.log 2 n)*n) ∧
      BinaryEntries m F ∧ (∀ j, (Fᴴ*F) j j = 1) ∧
      PosDef (F*Fᴴ) ∧ PosSemidef (((2:ℂ)*n/m) • 1 - F*Fᴴ) ∧
      (∃ i j : Fin n, i≠j ∧ ∀ l, F l i = F l j) ∧
      subframeLoss γ F ≤ B*(1525+16*Real.sqrt n) ∧
      ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark γ p ρ e →
        let D := A*(1525+16*Real.sqrt n)
        n*mmseGap p ρ e F ∈ Set.Icc 0 D ∧ n*capGap γ p ρ e F ∈ Set.Icc 0 D ∧
        ∀ k : ℕ, n*p=(k:ℝ) →
          n*|uniformErasure k ((Real.sqrt ρ:ℂ) • F) - (1-e)| ≤ D + 24*(1+R)/δ ∧
          n*|logLaw γ p e - uniformCapacity k F ρ| ≤ D + 24*(1+R)/δ := by
  obtain ⟨B,hB,h⟩ := frame hd
  obtain ⟨C,K,hc,hk,hu,hl⟩ := controls hd R
  refine ⟨B,R*C*B,hB,by positivity,?_⟩
  intro m n hm hn hg hδ
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨F,hspeed,hs,hf,hpos,hbnd,hrep,hD⟩ := h m n hm hn hg hδ
  refine ⟨F,hspeed,hspeed.adj,hs,hf,hpos,hbnd,hrep,hD,?_⟩
  intro p ρ e hp hr hb
  let g := (m:ℝ)/n
  have ha : (Fintype.card (Fin m):ℝ)=g*Fintype.card (Fin n) := by
    simp only [Fintype.card_fin,g]
    exact (div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  have he := unit_rt F hf
  have h1 := (rigid_gap F hd hg hp hr hc hk hl hu ha he hpos hb).2
  have h2 := upper_cap F hd hg hp hr hc hu ha he hpos hb
  have h3 := real_low F hd hg hp hr hc hk hl hu ha hf hpos hb
  rw [Fintype.card_fin] at h1 h2 h3
  have h4 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ R*C)
  rw [←mul_assoc] at h4
  have h5 := h1.trans h4
  have h6 := h2.trans h4
  have h7 : 0 ≤ δ^4/(2*K) := by positivity
  refine ⟨⟨h7.trans h3.1,h5⟩,⟨h7.trans h3.2,h6⟩,?_⟩
  intro k hk'
  have hm' : Fintype.card (Fin n)*p=(k:ℝ) := by simpa
  have hp0 := hd.trans_le hp.1
  have hq := hp.2.trans_lt (sub_lt_self _ hd)
  have hr0 := hd.trans_le hr.1
  have hv : 24*(1+ρ)/p ≤ 24*(1+R)/δ :=
    div_le_div₀ (by positivity) (by linarith [hr.2]) hd hp.1
  have ht := (uniform_trace _ hp0 hq hm' (scaled_energy F ρ hr0.le he)).trans hv
  have hl' := (uniform_log F hp0 hq hr0 hm' he).trans hv
  have hx := Nat.cast_nonneg (α:=ℝ) n
  rw [Fintype.card_fin,←abs_of_nonneg hx,←abs_mul,abs_le] at ht hl'
  unfold mmseGap at h5 h3
  unfold capGap at h6 h3
  constructor <;> rw [←abs_of_nonneg hx,←abs_mul,abs_le,abs_of_nonneg hx] <;> constructor <;>
    linarith [ht.1,ht.2,hl'.1,hl'.2,h3.1,h3.2]


end Binary

end ManovaMoments
