module

public import Proofs.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p e ρ δ R : ℝ}

abbrev Params := ℝ × ℝ × ℝ × ℝ

def sensible (δ R : ℝ) : Set Params :=
  Set.Icc δ (1-δ) ×ˢ Set.Icc δ (1-δ) ×ˢ Set.Icc (δ/2) R ×ˢ Set.Icc 0 1

def relevant (δ R : ℝ) : Set Params := sensible δ R ∩
  {x | x.1*x.2.2.2*(1-x.2.1*x.2.2.2) = x.2.2.1*(x.1-x.2.1*x.2.2.2)*(1-x.2.2.2)}

theorem compact_relevant (δ R : ℝ) : IsCompact (relevant δ R) := by
  apply IsCompact.inter_right
  · exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem closed_benchmark (hg : 0 < γ) (hp : 0 < p) (hq : p < 1) (hr : 0 < ρ)
    (hx : e ∈ Set.Icc (0:ℝ) 1) (hb : γ*e*(1-p*e) = ρ*(γ-p*e)*(1-e)) : Benchmark γ p ρ e := by
  have he : e < 1 := hx.2.lt_of_ne (by
    rintro rfl
    have hh := mul_pos hg (sub_pos.mpr hq)
    linarith)
  have he' : p*e < γ := by
    by_contra! h
    have h1 := pos_of_mul_pos_right (hg.trans_le h) hp.le
    have h2 : 0 < 1-p*e := by nlinarith
    linarith only [hb,mul_pos (mul_pos hg h1) h2,
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr h))
      (sub_pos.mpr he).le]
  refine ⟨hx.1,he,he',?_⟩
  field_simp
  linarith

theorem stability_continuous (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hr : 0 < ρ) (hb : Benchmark γ p ρ e) :
    ContinuousAt (fun x : Params => stabilityCost x.1 x.2.1 x.2.2.1 x.2.2.2)
      (γ,p,ρ,e) := by
  have hq' := sub_pos.mpr hq
  have hv := sub_pos.mpr hb.2.1
  have hs := steady_pos hg hr hb
  have hb' := base_pos hg hr hb
  have hm := sub_pos.mpr ((div_lt_one hg).mpr hb.2.2.1)
  unfold stabilityCost rigidConstant tightCost projBudget totalCost flowConstant offCost fac residual
  unfold base at *
  unfold steady at *
  unfold gapSlope
  fun_prop (disch := simp only; positivity)

theorem upper_continuous (hg : 0 < γ) (hp : 0 < p) (hq : p < 1) (ρ : ℝ) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => upperRate x.1 x.2.1 x.2.2) (γ,p,ρ) := by
  have := sub_pos.mpr hq
  unfold upperRate blowup ceilingRate
  fun_prop (disch := simp only; positivity)

def UpperControl (δ R C : ℝ) : Prop :=
  ∀ γ p ρ, γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc 0 R →
    upperRate γ p ρ ≤ C
def LowerControl (δ R K : ℝ) : Prop :=
  ∀ γ p ρ e, γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc (δ/2) R →
    Benchmark γ p ρ e → stabilityCost γ p ρ e ≤ K

theorem controls (hd : 0 < δ) (R : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ UpperControl δ R C ∧ LowerControl δ R K := by
  have ht := (isCompact_Icc (a:=δ) (b:=1-δ)).prod
    ((isCompact_Icc (a:=δ) (b:=1-δ)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=R)))
  obtain ⟨C,hC⟩ := ht.bddAbove_image (f:=fun x => upperRate x.1 x.2.1 x.2.2)
    (continuousOn_of_forall_continuousAt (by
      rintro ⟨γ,p,ρ⟩ ⟨hg,hp,_⟩
      exact upper_continuous (hd.trans_le hg.1) (hd.trans_le hp.1) (hp.2.trans_lt (by linarith)) ρ))
  obtain ⟨K,hK⟩ := (compact_relevant δ R).bddAbove_image
    (f:=fun x => stabilityCost x.1 x.2.1 x.2.2.1 x.2.2.2)
    (continuousOn_of_forall_continuousAt (by
      rintro ⟨γ,p,ρ,e⟩ ⟨⟨hg,hp,hr,hx⟩,hb⟩
      have hh := hd.trans_le hg.1
      have hp' := hd.trans_le hp.1
      have hq := hp.2.trans_lt (show 1-δ < 1 by linarith)
      have hr' := (half_pos hd).trans_le hr.1
      exact stability_continuous hh hp' hq hr' (closed_benchmark hh hp' hq hr' hx hb)))
  refine ⟨max 1 C,max 1 K,lt_max_of_lt_left zero_lt_one,lt_max_of_lt_left zero_lt_one,?_,?_⟩
  · intro γ p ρ hg hp hr
    exact (hC ⟨(γ,p,ρ),⟨hg,hp,hr⟩,rfl⟩).trans (le_max_right _ _)
  intro γ p ρ e hg hp hr hb
  have hh : γ*e*(1-p*e) = ρ*(γ-p*e)*(1-e) := by
    have h := hb.2.2.2
    have hg' := hd.trans_le hg.1
    field_simp at h
    linarith
  exact (hK ⟨(γ,p,ρ,e),⟨⟨hg,hp,hr,hb.1,hb.2.1.le⟩,hh⟩,rfl⟩).trans (le_max_right _ _)

end ManovaMoments
