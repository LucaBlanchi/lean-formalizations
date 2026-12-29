module

public import Proofs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix MeasureTheory
open scoped NNReal ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem alternating_moments (A : Mat ι) (ha : ‖A‖ ≤ 1) (hd : ∀ i, A i i = 0)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (r : ℕ) :
    ‖Alternating p A (r+1)‖ ≤ 100^r*((p*(1-p))^2 * energy A) := by
  exact alternating_bound hp ha hd r

theorem manova_unique (γ p : ℝ) (hg : 0 < γ) : ∃! a, IsMANOVA γ p a := by
  exact ⟨_,reference_quadratic γ p,fun _ ha => unique_law hg ha⟩

theorem centered_moments [Nonempty κ] (γ p : ℝ) (hg : 0 < γ ∧ γ ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (F : Matrix κ ι ℂ) (hf : Tight γ F) (a : ℕ → ℂ) (ha : IsMANOVA γ p a)
    (r : ℕ) (hr : 1 ≤ r) :
    ‖moment γ p F r - a r‖ ≤ 102^r*(p*(1-p))^2*γ^3*coherence F := by
  rw [unique_law hg.1 ha]
  exact hf.bound ⟨hg.1.le,hg.2⟩ hp r hr

theorem fourth_error [Nonempty κ] (γ p : ℝ) (hg : 0 < γ)
    (F : Matrix κ ι ℂ) (hf : Tight γ F) (a : ℕ → ℂ) (ha : IsMANOVA γ p a) :
    ‖moment γ p F 4 - a 4‖ = (p*(1-p))^2*γ^3*coherence F := by
  rw [unique_law hg ha]
  exact hf.sharp hg.le p

theorem sharp_example (n : ℕ) (hn : 0 < n) :
    ∃ F : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ, Tight (1/2) F ∧ coherence F = 1/n ∧
      ∀ a, IsMANOVA (1/2) (1/2) a →
        ‖moment (1/2) (1/2) F 4 - a 4‖ = 1/(128*n) := by
  have hw := Complex.isPrimitiveRoot_exp n hn.ne'
  have hf := pair_tight _ (dft_unit hn hw)
  have he := pair_coherence hn hw
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨_,hf,he,fun a ha => ?_⟩
  rw [fourth_error _ _ (by norm_num) _ hf _ ha,he]
  ring

theorem unique_benchmark (γ p ρ : ℝ) (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hr : 0 < ρ) : ∃! e, Benchmark γ p ρ e := by
  exact benchmark_exists hg hp hq hr

theorem error_lower_bound [Nonempty ι] [Nonempty κ] (γ p ρ e : ℝ)
    (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) :
    1-e ≤ erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) := by
  exact mmse _ hp hq hg hr hγ (scaled_energy F _ hr.le he) hb

theorem capacity_upper_bound [Nonempty ι] [Nonempty κ] (γ p ρ e : ℝ)
    (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (_hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) :
    capacity p F ρ ≤ logLaw γ p e := by
  exact log_capacity F hp hq hg hγ he hb

theorem singular_rigidity [Nonempty ι] [Nonempty κ] (γ p ρ e : ℝ)
    (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) :
    deviation γ F ≤ rigidConstant γ p ρ e * Fintype.card ι *
      (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) := by
  exact rigidity F hp hq hg hr hγ he hb

theorem full_rigidity [Nonempty ι] [Nonempty κ] (γ p ρ e : ℝ)
    (F : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) :
    subframeLoss γ F ≤ stabilityCost γ p ρ e * Fintype.card ι *
      (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) := by
  exact stability F hp hq hg hr hγ he h hb

theorem uniform_rigidity (δ R : ℝ) (hd : 0 < δ) (hR : 0 < R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (γ p ρ e : ℝ) (F : Matrix J I ℂ),
      γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R →
      (Fintype.card J:ℝ) = γ*Fintype.card I → rt (Fᴴ * F) = Fintype.card I →
      PosDef (F*Fᴴ) → Benchmark γ p ρ e →
      ∀ d ∈ ({mmseGap p ρ e F, capGap γ p ρ e F} : Set ℝ),
      c*subframeLoss γ F ≤ Fintype.card I*d ∧ Fintype.card I*d ≤ C*subframeLoss γ F := by
  obtain ⟨C,K,hc,hk,hu,hl⟩ := controls hd R
  refine ⟨(2*K)⁻¹,R*C,by positivity,by positivity,?_⟩
  intro I J _ _ _ _ _ _ γ p ρ e F hg hp hr hγ he h hb d hmem
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases hmem with rfl|hmem
  · exact rigid_gap F hd hg hp hr hc hk hl hu hγ he h hb
  rw [Set.mem_singleton_iff.mp hmem]
  exact ⟨lower_cap F hd hg hp hr hk hl hγ he h hb,upper_cap F hd hg hp hr hc hu hγ he h hb⟩

theorem optimal_order (δ R : ℝ) (hd : 0 < δ) (hR : 0 < R) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ m n : ℕ, 0 < m → m < n → (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
    (∀ (F : Matrix (Fin m) (Fin n) ℂ), PosDef (F*Fᴴ) → (∀ i, (Fᴴ*F) i i = 1) →
      ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark ((m:ℝ)/n) p ρ e →
      c ≤ n*mmseGap p ρ e F ∧ c ≤ n*capGap ((m:ℝ)/n) p ρ e F) ∧
    ∃ F : Matrix (Fin m) (Fin n) ℂ, PosDef (F*Fᴴ) ∧ (∀ i, (Fᴴ*F) i i = 1) ∧
      (∀ i j, (F i j).im = 0) ∧ ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) →
      ρ ∈ Set.Icc δ R → Benchmark ((m:ℝ)/n) p ρ e →
      n*mmseGap p ρ e F ≤ A ∧ n*capGap ((m:ℝ)/n) p ρ e F ≤ A := by
  obtain ⟨C,K,hc,hk,hu,hl⟩ := controls hd R
  refine ⟨δ^4/(2*K),(R*C)^2*K*(1525/δ),by positivity,by positivity,?_⟩
  intro m n hm hmn hg
  refine ⟨?_,real_upper hm hmn.le hd hR hc hk hl hu hg⟩
  intro F h hf p ρ e hp hr hb
  have hn := hm.trans hmn
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hγ : (Fintype.card (Fin m):ℝ) = ((m:ℝ)/n)*Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact (div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  simpa only [Fintype.card_fin] using real_low F hd hg hp hr hc hk hl hu hγ hf h hb

theorem fixed_size (δ R : ℝ) (hd : 0 < δ) (hR : 0 < R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (k : ℕ) (γ p ρ e : ℝ) (F : Matrix J I ℂ),
      γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R →
      Fintype.card I * p = (k:ℝ) →
      (Fintype.card J:ℝ) = γ*Fintype.card I → rt (Fᴴ * F) = Fintype.card I →
      PosDef (F*Fᴴ) → Benchmark γ p ρ e →
      ∀ d ∈ ({uniformErasure k (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e),
        logLaw γ p e - uniformCapacity k F ρ} : Set ℝ),
      c*subframeLoss γ F - 24*(1+R)/δ ≤ Fintype.card I*d ∧
      Fintype.card I*d ≤ C*subframeLoss γ F + 24*(1+R)/δ := by
  obtain ⟨c,C,hc,hC,h⟩ := uniform_rigidity δ R hd hR
  refine ⟨c,C,hc,hC,?_⟩
  intro I J _ _ _ _ _ _ k γ p ρ e F hg hp hr hm hγ he hpos hb d hmem
  have hp0 := hd.trans_le hp.1
  have hp1 : p < 1 := hp.2.trans_lt (sub_lt_self _ hd)
  have hr0 := hd.trans_le hr.1
  have ha := h γ p ρ e F hg hp hr hγ he hpos hb
  have hu : 24*(1+ρ)/p ≤ 24*(1+R)/δ :=
    div_le_div₀ (by positivity) (by linarith [hr.2]) hd hp.1
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card I)
  rcases hmem with rfl|hmem
  · obtain ⟨hl,hh⟩ := ha (mmseGap p ρ e F) (by simp)
    have ht := (uniform_trace _ hp0 hp1 hm (scaled_energy F ρ hr0.le he)).trans hu
    rw [←abs_of_nonneg hn,←abs_mul,abs_le] at ht
    unfold mmseGap at hl hh
    constructor <;> linarith [ht.1,ht.2]
  rw [Set.mem_singleton_iff.mp hmem]
  obtain ⟨hl,hh⟩ := ha (capGap γ p ρ e F) (by simp)
  have ht := (uniform_log F hp0 hp1 hr0 hm he).trans hu
  rw [←abs_of_nonneg hn,←abs_mul,abs_le] at ht
  unfold capGap at hl hh
  constructor <;> linarith [ht.1,ht.2]

theorem density_formula (γ p : ℝ) (hg : 0 < γ) (hr : γ < 1)
    (hp : 0 < p) (hq : p < 1) :
    MeasureTheory.IntegrableOn (weight γ p) (bulk γ p) ∧ sigmaLaw γ p (fun _ => 1)=1 ∧
    IsMANOVA γ p (fun j => (nuLaw γ p (fun x => (x-p)^j):ℂ)) ∧
    ∀ ρ e : ℝ, 0 < ρ → Benchmark γ p ρ e →
      sigmaLaw γ p (fun x => (1+ρ*(x/γ))⁻¹) = 1-e ∧
      sigmaLaw γ p (fun x => Real.log (1+ρ*(x/γ))) = logLaw γ p e := by
  have h : Interior γ p := ⟨hg,hr,hp,hq⟩
  exact ⟨h.weight_eval.1,h.sigma_one,h.nu_is_manova,fun _ _ hρ hB =>
    ⟨h.sigma_error hρ hB,h.sigma_log hρ hB⟩⟩

theorem power_reference (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1) (hm : 0 < μ {x | 0 < x}) :
    ∃! b : ℝ≥0, 0 < b ∧ (∫ x, centred (γ/(γ+b)) b x ∂μ) = 0 := by
  exact power_root hg hg' hm

theorem power_capacity (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) (F : Matrix κ ι ℂ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι) :
    Integrable (fun x => Real.log (powerDet F x)) (Measure.pi (fun _ : ι => μ)) ∧
    powerCapacity μ F + ((b:ℝ)/(γ+b))^2/4 * deviation γ F / Fintype.card ι ≤ powerLaw μ γ b := by
  exact iid_capacity hg hg' hb hc hi F hγ he

theorem power_error (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (F : Matrix κ ι ℂ) (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (hf : F*Fᴴ = ((γ⁻¹:ℝ):ℂ) • (1:Mat κ)) :
    1-γ/(γ+b)*b ≤ powerError μ γ F := by
  exact iid_mmse hg hg' hb rfl hc F hγ hf

theorem power_lower_rigidity (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (hv : 0 < μ {x | x ≠ b}) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      subframeLoss γ F ≤ K*(Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F)) := by
  exact iid_lower hg hg' hb hc hi hv

theorem power_upper_rigidity (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    {R : ℝ≥0} (hm : ∀ᵐ x ∂μ, x ≤ R) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F) ≤ K * subframeLoss γ F := by
  exact iid_upper hg hg' hb hc hm

theorem power_unbounded_rigidity (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (γ : ℝ) (b : ℝ≥0) (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      powerLaw μ γ b-powerCapacity μ F ≤ K * (subframeLoss γ F/Fintype.card ι) + ε := by
  exact iid_unbounded hg hg' hb hc hi ε hε

open Filter Topology

variable {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {δ : ℝ}

theorem power_uniform_lower (hd : 0 < δ) (hv : ∀ b : ℝ≥0, 0 < μ {x | x ≠ b})
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      subframeLoss γ F ≤ K*(Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F)) := by
  exact UniformPower.lower hd (UniformPower.supported hv) hv hi

theorem power_uniform_upper (hd : 0 < δ) (hm : 0 < μ {x | 0 < x})
    (hint : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (ε : ℝ) (hε : 0 ≤ ε) (ok : 0 < ε ∨ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      powerLaw μ γ b-powerCapacity μ F ≤ K * (subframeLoss γ F/Fintype.card ι) + ε := by
  exact UniformPower.upper hd hm hint ε hε ok

theorem power_limit (hd : 0 < δ) (hv : ∀ b : ℝ≥0, 0 < μ {x | x ≠ b})
    (hint : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (γ : ℕ → ℝ) (b : ℕ → ℝ≥0) (hg : ∀ n, γ n ∈ Set.Icc δ (1-δ))
    (hb : ∀ n, 0 < b n) (hc : ∀ n, ∫ t, centred (γ n/(γ n+b n)) (b n) t ∂μ = 0)
    (ι κ : ℕ → Type) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
    (F : ∀ n, Matrix (κ n) (ι n) ℂ) (hf : ∀ n, PosDef (F n*(F n)ᴴ))
    (hγ : ∀ n, (Fintype.card (κ n):ℝ) = γ n*Fintype.card (ι n))
    (he : ∀ n, rt ((F n)ᴴ * F n) = Fintype.card (ι n)) :
    Tendsto (fun n => powerLaw μ (γ n) (b n) - powerCapacity μ (F n)) atTop (𝓝 0) ↔
      Tendsto (fun n => subframeLoss (γ n) (F n)/Fintype.card (ι n)) atTop (𝓝 0) := by
  exact UniformPower.limit hd hv hint γ b hg hb hc ι κ F hf hγ he

end ManovaMoments
