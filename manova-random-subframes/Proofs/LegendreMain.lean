module

public import Proofs.Numerals
public import Proofs.LegendreOperator
public import Proofs.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Legendre
open ZMod
variable {N m d : ℕ} [Fact N.Prime]
local notation "K" => ZMod N
local notation "ψ" => ZMod.stdAddChar

variable {δ R : ℝ}

attribute [local instance] twoAtLeastTwo threeAtLeastTwo in
def budget (N d : ℕ) := 680 + 5*(d:ℝ) + 48*(3+2*Real.log N)^4

theorem dimension (N m d : ℕ) [Fact N.Prime] :
    (Fintype.card (Fin m):ℝ)=((m:ℝ)/(N+d))*Fintype.card (ZMod N ⊕ Fin d) := by
  have hn := N_pos N
  simp only [Fintype.card_sum,Fintype.card_fin,ZMod.card,Nat.cast_add]
  rw [div_mul_cancel₀ _ (by positivity)]

theorem defect (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N m d : ℕ) [Fact N.Prime], 2<N → 0<m → m≤N →
      (m:ℝ)/(N+d) ∈ Set.Icc δ (1-δ) →
      let F := frame N m d
      (∀ j, (Fᴴ*F) j j = 1) ∧ PosDef (F*Fᴴ) ∧
      subframeLoss ((m:ℝ)/(N+d)) F ≤ B * budget N d := by
  obtain ⟨C,K₀,hc,hk,hu,hl⟩ := controls hd 1
  refine ⟨K₀*C,by positivity,?_⟩
  intro N m d _ hN hm hm' hg
  have h2 : (2:ZMod N) ≠ 0 := by
    have hh := ZMod.val_cast_of_lt hN
    norm_num at hh
    intro he
    rw [he,ZMod.val_zero] at hh
    omega
  have hq : ringChar (ZMod N) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let F := frame N m d
  let g := (m:ℝ)/(N+d)
  let A := padded N m d
  have hip : 0 < g := hd.trans_le hg.1
  have hiq : g < 1 := hg.2.trans_lt (sub_lt_self _ hd)
  have he : rt (Fᴴ*F) = Fintype.card (ZMod N ⊕ Fin d) := unit_rt F (unit hm d)
  have hp := main_pos h2 hq hm hm' d
  refine ⟨unit hm d,hp,?_⟩
  obtain ⟨e,hb,_⟩ := benchmark_exists hip hip hiq zero_lt_one
  have ha := dimension N m d
  have hs := stability F hip hiq hip zero_lt_one ha he hp hb
  rw [mul_assoc] at hs
  have hmse : 0 ≤ mmseGap g 1 e F := sub_nonneg.mpr (mmse _ hip hiq hip zero_lt_one ha
    (scaled_energy F _ zero_le_one he) hb)
  have ht : diagCost (Aᴴ*A) g + offFourth (Aᴴ*A) ≤ budget N d :=
    (fit h2 hq hm' d).trans (by unfold budget;linarith [Nat.cast_nonneg (α:=ℝ) d])
  have hdist : sqm ((Real.sqrt 1:ℂ) • F - (Real.sqrt (1/g):ℂ) • A) ≤ 1/g * budget N d :=
    (distance hm hm' d).trans (mul_le_mul_of_nonneg_left (by
      unfold budget;linarith [show 0 ≤ (3+2*Real.log N)^4 by positivity]) (by positivity))
  have hh := upper_compare F hip hiq hip hiq zero_lt_one ha he A (padded_ortho h2 hq hm' d)
    _ ht hdist hb
  rw [one_mul] at hh
  have hu' := hu _ _ _ hg hg ⟨zero_le_one,le_refl 1⟩
  have hl' := hl _ _ _ _ hg hg ⟨by linarith [hg.1],le_refl 1⟩ hb
  have hnD : 0 ≤ budget N d := by unfold budget;positivity
  rw [mul_assoc]
  exact hs.trans (mul_le_mul hl' (hh.trans
    (mul_le_mul_of_nonneg_right hu' hnD)) (by positivity) hk.le)

theorem rates (hd : 0 < δ) (hR : 0 < R) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ (N m d : ℕ) [Fact N.Prime], 2<N → 0<m → m≤N →
      (m:ℝ)/(N+d) ∈ Set.Icc δ (1-δ) →
      let F := frame N m d
      let n := (N:ℝ)+d
      let γ := (m:ℝ)/n
      Binary.BinaryEntries m F ∧ (∀ j, (Fᴴ*F) j j = 1) ∧ PosDef (F*Fᴴ) ∧
      subframeLoss γ F ≤ B * budget N d ∧
      ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark γ p ρ e →
        let D := A * budget N d
        n*mmseGap p ρ e F ∈ Set.Icc 0 D ∧ n*capGap γ p ρ e F ∈ Set.Icc 0 D ∧
        ∀ k : ℕ, n*p=(k:ℝ) →
          n*|uniformErasure k ((Real.sqrt ρ:ℂ) • F) - (1-e)| ≤ D + 24*(1+R)/δ ∧
          n*|logLaw γ p e - uniformCapacity k F ρ| ≤ D + 24*(1+R)/δ := by
  obtain ⟨B,hB,h⟩ := defect hd
  obtain ⟨C,K₀,hc,hk,hu,hl⟩ := controls hd R
  refine ⟨B,R*C*B,hB,by positivity,?_⟩
  intro N m d _ hN hm hm' hg
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨hf,hpos,hD⟩ := h N m d hN hm hm' hg
  refine ⟨sign N m d,hf,hpos,hD,?_⟩
  intro p ρ e hp hr hb
  let F := frame N m d
  have ha := dimension N m d
  have he := unit_rt F hf
  have h1 := (rigid_gap F hd hg hp hr hc hk hl hu ha he hpos hb).2
  have h2 := upper_cap F hd hg hp hr hc hu ha he hpos hb
  have h3 := real_low F hd hg hp hr hc hk hl hu ha hf hpos hb
  simp only [Fintype.card_sum,Fintype.card_fin,ZMod.card,Nat.cast_add] at h1 h2 h3
  have h4 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ R*C)
  rw [←mul_assoc] at h4
  have h5 := h1.trans h4
  have h6 := h2.trans h4
  have h7 : 0 ≤ δ^4/(2*K₀) := by positivity
  refine ⟨⟨h7.trans h3.1,h5⟩,⟨h7.trans h3.2,h6⟩,?_⟩
  intro k hk'
  have hm' : Fintype.card (ZMod N ⊕ Fin d)*p=(k:ℝ) := by simpa [ZMod.card]
  have hp0 := hd.trans_le hp.1
  have hq := hp.2.trans_lt (sub_lt_self _ hd)
  have hr0 := hd.trans_le hr.1
  have hv : 24*(1+ρ)/p ≤ 24*(1+R)/δ :=
    div_le_div₀ (by positivity) (by linarith [hr.2]) hd hp.1
  have ht := (uniform_trace _ hp0 hq hm' (scaled_energy F ρ hr0.le he)).trans hv
  have hl' := (uniform_log F hp0 hq hr0 hm' he).trans hv
  have hx : 0 ≤ (N:ℝ)+d := by positivity
  simp only [Fintype.card_sum,Fintype.card_fin,ZMod.card,Nat.cast_add] at ht hl'
  rw [←abs_of_nonneg hx,←abs_mul,abs_le] at ht hl'
  unfold mmseGap at h5 h3
  unfold capGap at h6 h3
  change (N+d:ℝ)*|uniformErasure k ((Real.sqrt ρ:ℂ) • F) - (1-e)| ≤ _ ∧
    (N+d:ℝ)*|logLaw ((m:ℝ)/(N+d)) p e - uniformCapacity k F ρ| ≤ _
  constructor <;> rw [←abs_of_nonneg hx,←abs_mul,abs_le] <;> (try rw [abs_of_nonneg hx]) <;> constructor <;>
    linarith [ht.1,ht.2,hl'.1,hl'.2,h3.1,h3.2]

end Legendre

end ManovaMoments
