module

public import Proofs.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n : ℕ} {γ p e ρ δ R C K : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem unit_rt (F : Matrix κ ι ℂ) (hf : ∀ i, (Fᴴ*F) i i=1) :
    rt (Fᴴ*F) = Fintype.card ι := by
  simp [rt,trace,hf]

theorem real_low [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (hd : 0 < δ) (hg : γ ∈ Set.Icc δ (1-δ)) (hp : p ∈ Set.Icc δ (1-δ))
    (hr : ρ ∈ Set.Icc δ R) (hc : 0 < C) (hk : 0 < K)
    (hl : LowerControl δ R K) (hu : UpperControl δ R C)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : ∀ i, (Fᴴ*F) i i = 1)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) :
    δ^4/(2*K) ≤ Fintype.card ι*mmseGap p ρ e F ∧
    δ^4/(2*K) ≤ Fintype.card ι*capGap γ p ρ e F := by
  have hh : δ^4 ≤ (γ*(1-γ))^2 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq δ]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hg.1 (by linarith [hg.2]) hd.le (hd.trans_le hg.1).le) 2
  have hD := hh.trans (frame_floor F (hd.trans_le hg.1) (by linarith [hg.2]) hγ)
  rw [div_le_iff₀' (by positivity),div_le_iff₀' (by positivity)]
  exact ⟨hD.trans (rigid_gap F hd hg hp hr hc hk hl hu hγ (unit_rt F he) h hb).1,
    hD.trans (lower_cap F hd hg hp hr hk hl hγ (unit_rt F he) h hb)⟩

theorem real_upper (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < δ) (hR : 0 < R)
    (hc : 0 < C) (hk : 0 < K)
    (hl : LowerControl δ R K) (hu : UpperControl δ R C) (hg : (m:ℝ)/n ∈ Set.Icc δ (1-δ)) :
    ∃ F : Matrix (Fin m) (Fin n) ℂ, PosDef (F*Fᴴ) ∧ (∀ i, (Fᴴ*F) i i = 1) ∧
      (∀ i j, (F i j).im = 0) ∧ ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) →
      ρ ∈ Set.Icc δ R → Benchmark ((m:ℝ)/n) p ρ e →
      n*mmseGap p ρ e F ≤ (R*C)^2*K*(1525/δ) ∧ n*capGap ((m:ℝ)/n) p ρ e F ≤ (R*C)^2*K*(1525/δ) := by
  have hn := hm.trans_le hmn
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨Z,hz,he,hfit⟩ := real_rows m n hn hmn
  obtain ⟨F,h,hf,hreal,hbnd⟩ := normalization Z hz he
  refine ⟨F,h,hf,hreal,?_⟩
  intro p ρ e hp hr hb
  let g := (m:ℝ)/n
  have hg0 : 0 < g := hd.trans_le hg.1
  have hg1 : g < 1 := hg.2.trans_lt (by linarith)
  have hp0 := hd.trans_le hp.1
  have hq := hp.2.trans_lt (show 1-δ < 1 by linarith)
  have hr0 := hd.trans_le hr.1
  have hγ : (Fintype.card (Fin m):ℝ) = g*Fintype.card (Fin n) := by
    simp only [Fintype.card_fin,g]
    exact (div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  have hdg : δ ≤ g := hg.1
  have ht : diagCost (Zᴴ*Z) g+offFourth (Zᴴ*Z) ≤ 1525/δ :=
    hfit.trans (le_div_self (by norm_num) hd (hdg.trans hg1.le))
  have hdn : 0 ≤ diagCost (Zᴴ*Z) g := sum_nonneg fun _ _ => sq_nonneg _
  have hx : diagCost (Zᴴ*Z) g ≤ (1525/δ)*g := by
    have hh := (le_add_of_nonneg_right (offFourth_pos (Zᴴ*Z))).trans hfit
    refine hh.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hd];linarith
  have hb' := hbnd g ρ hg0 hr0
  have ha := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ρ/g^2)
  rw [show ρ/g^2*(1525/δ*g) = ρ/g*(1525/δ) by field_simp] at ha
  have hmse := upper_compare F hp0 hq hg0 hg1 hr0 hγ (unit_rt F hf) Z hz _ ht (hb'.trans ha) hb
  have hbound := stability F hp0 hq hg0 hr0 hγ (unit_rt F hf) h hb
  rw [mul_assoc] at hbound
  have hgap : 0 ≤ mmseGap p ρ e F := sub_nonneg.mpr (mmse _ hp0 hq hg0 hr0 hγ
    (scaled_energy F _ hr0.le (unit_rt F hf)) hb)
  have hupper := hu g p ρ hg hp ⟨hr0.le,hr.2⟩
  have hlower := hl g p ρ e hg hp ⟨by linarith [hr.1],hr.2⟩ hb
  have hd' : subframeLoss g F ≤ K*(R*C*(1525/δ)) := by
    have h1 := (mul_le_mul_of_nonneg_left hupper hr0.le).trans (mul_le_mul_of_nonneg_right hr.2 hc.le)
    exact hbound.trans (mul_le_mul hlower (hmse.trans
      (mul_le_mul_of_nonneg_right h1 (by positivity))) (by positivity :
      0 ≤ Fintype.card (Fin n) * mmseGap p ρ e F) hk.le)
  have he' := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ R*C)
  rw [show R*C*(K*(R*C*(1525/δ))) = (R*C)^2*K*(1525/δ) by ring] at he'
  have hv := (rigid_gap F hd hg hp hr hc hk hl hu hγ (unit_rt F hf) h hb).2.trans he'
  have hv' := (upper_cap F hd hg hp hr hc hu hγ (unit_rt F hf) h hb).trans he'
  simpa only [Fintype.card_fin,g] using And.intro hv hv'

end ManovaMoments
