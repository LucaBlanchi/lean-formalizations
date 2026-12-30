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
    (∀ (F : Matrix (Fin m) (Fin n) ℂ), rt (Fᴴ*F) = Fintype.card (Fin n) →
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
  intro F hf p ρ e hp hr hb
  have hn := hm.trans hmn
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hγ : (Fintype.card (Fin m):ℝ) = ((m:ℝ)/n)*Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact (div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  simpa only [Fintype.card_fin] using energy_low F hd hg hp hr hk hl hγ hf hb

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

theorem fourier_frame {m n : ℕ} [NeZero n] (hm : 0 < m) (hmn : m < n) :
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
      Tight ((m:ℝ)/n) (harmonicFrame m n T e) ∧
      (∀ i j, (harmonicFrame m n T e i j).im = 0) ∧
      subframeLoss ((m:ℝ)/n) (harmonicFrame m n T e) ≤ 21400 := by
  exact harmonic_choice hm hmn

theorem fourier_rates {R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℕ) [NeZero n], 0 < m → m < n →
    (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
    let F := harmonicFrame m n T e
    Tight ((m:ℝ)/n) F ∧ (∀ i j, (F i j).im = 0) ∧ subframeLoss ((m:ℝ)/n) F ≤ 21400 ∧
    ∀ p ρ y : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark ((m:ℝ)/n) p ρ y →
      n*mmseGap p ρ y F ≤ A ∧ n*capGap ((m:ℝ)/n) p ρ y F ≤ A := by
  exact harmonic_rates hd hR

theorem power_error_square {γ : ℝ} {b : ℝ≥0} [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (F : Matrix κ ι ℂ) (hf : Tight γ F) :
    (powerError μ γ F - (1-γ/(γ+b)*b))^2 ≤ 4*(powerLaw μ γ b-powerCapacity μ F) := by
  exact power_squared hg hg' hb hc hi F hf

theorem power_error_uniform (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) (ε : ℝ)
    (ok : 0 < ε ∨ ε=0 ∧ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ), Tight γ F →
      powerError μ γ F - (1-γ/(γ+b)*b) ≤ Real.sqrt (K*(subframeLoss γ F/Fintype.card ι)) + ε := by
  exact power_error_control hd hm ε ok

theorem fourier_powers (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) (ε : ℝ)
    (ok : 0 < ε ∨ ε=0 ∧ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℕ) [NeZero n], 0 < m → m < n →
    (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
    let F := harmonicFrame m n T e
    let γ := (m:ℝ)/n
    Tight γ F ∧ (∀ i j, (F i j).im = 0) ∧ subframeLoss γ F ≤ 21400 ∧
    ∀ b : ℝ≥0, 0 < b → (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
      powerError μ γ F - (1-γ/(γ+b)*b) ∈ Set.Icc 0 (Real.sqrt (A/n)+ε) ∧
      (Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ →
       powerLaw μ γ b-powerCapacity μ F ∈ Set.Icc 0 (A/n+ε)) := by
  exact harmonic_power_rates hd hm ε ok

theorem bias_parameter (γ p ρ y : ℝ) (hg : 0 < γ) (hg' : γ < 1)
    (hp : 0 < p) (hq : p < 1) (hr : 0 < ρ) (hb : Benchmark γ p ρ y) :
    Bias.xOf γ p ρ = Bias.weight γ p (Bias.time γ p y) ∧ Bias.xOf γ p ρ ∈ Set.Ioo 0 1 ∧
    HasDerivAt (Bias.xOf γ p) (2*Bias.xOf γ p ρ / Bias.elasticity γ p (Bias.time γ p y) / ρ) ρ ∧
    0 < deriv (Bias.xOf γ p) ρ := by
  exact Bias.parameter_spec γ p ρ y hg hg' hp hq hr hb

theorem bias_spectrum (F : Matrix κ ι ℂ) (γ : ℝ) (hf : Bias.ETF γ F)
    (hg : 0 < γ) (hg' : γ < 1) (hn : 1 < Fintype.card ι)
    (x : ℝ) (hx : x ∈ Set.Ioo 0 1) (m : Option ℕ) :
    let Q := Bias.phase γ (gram γ F)
    IsHermitian (Bias.square Q) ∧ 0 < (1-(x:ℂ) • Bias.square Q).det ∧
    DifferentiableAt ℝ (Bias.logBias m Q) x := by
  exact Bias.determinant_spec F γ hf hg hg' hn x hx m

theorem etf_bias (hd : 0 < δ) (R ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix κ ι ℂ) (γ p ρ y : ℝ), N ≤ Fintype.card ι →
    γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R →
    Benchmark γ p ρ y → Bias.ETF γ F →
    let Q := Bias.phase γ (gram γ F)
    let x := Bias.xOf γ p ρ
    |Fintype.card ι*p*capGap γ p ρ y F - Bias.logBias none Q x| ≤ ε ∧
    |Fintype.card ι*p*mmseGap p ρ y F - ρ*deriv (Bias.xOf γ p) ρ*deriv (Bias.logBias none Q) x| ≤ ε ∧
    ∀ k : ℕ, (Fintype.card ι:ℝ)*p=k →
    |Fintype.card ι*p*(logLaw γ p y - uniformCapacity k F ρ) - Bias.logBias (some k) Q x| ≤ ε ∧
    |Fintype.card ι*p*(uniformErasure k (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-y)) -
      ρ*deriv (Bias.xOf γ p) ρ*deriv (Bias.logBias (some k) Q) x| ≤ ε := by
  exact Bias.uniform_bias hd R ε he

theorem etf_continuum :
    ∃ w : ∀ l, Paley.Sample l,
    (∀ e f : Bool, ∀ ρ : ℝ, 0<ρ →
      StrictAntiOn (Paley.coefficient e f ρ) (Set.Icc (0:ℝ) 1) ∧
      ContinuousOn (Paley.coefficient e f ρ) (Set.Icc (0:ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, Tendsto (fun l => Paley.statistic (w l) e f ρ s)
        atTop (𝓝 (Paley.coefficient e f ρ s))) ∧
    ∀ e : Bool, ∃ a b : ℝ, 0<a ∧ a<b ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ ρ ∈ Set.Ioo a b,
      Paley.statistic (w l) e true ρ 1 < 0 ∧ 0 < Paley.statistic (w l) e true ρ 0 ∧
      ∃ s ∈ Set.Ioo (0:ℝ) 1, Paley.statistic (w l) e true ρ s=0 := by
  exact Paley.continuum

theorem power_counterexample :
    ∃ (μ : Measure ℝ≥0) (F : Matrix (Fin 4) (Fin 8) ℂ),
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x = 1 ∨ x = 1000000000000) ∧
      μ.real {1} = 997001999999000001/997999999999002000 ∧
      μ.real {1000000000000} = 998000000001999/997999999999002000 ∧
      (∀ i, (Fᴴ*F) i i = 1) ∧
      let b : ℝ≥0 := 1001/998
      let h : ℝ := (1/2)/(1/2+b)
      (∫ x, centred h b x ∂μ) = 0 ∧ powerError μ (1/2) F < 1-h*b := by
  exact Failure.explicit_failure

theorem convex_comparison
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (hd : Tendsto (fun n => (diagCost (rowProjection (F n)) (r n) +
      offFourth (rowProjection (F n))) / Fintype.card (I n)) atTop (𝓝 0))
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : ConvexOn ℝ (Set.Ici 0) f)
    (ε : ℝ) (heps : 0 < ε) :
    ∀ᶠ n in atTop, sigmaLaw γ p (fun x => f (x/γ)) - ε ≤ ConvexLaw.active (s n) (mode n) (F n) f := by
  exact ConvexLaw.all_convex I J F r s mode γ p hg hp hr hs hk hγ hn hr' hs' hF he hd f hc hf ε heps

theorem one_observation
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (error : Bool) (ρ : ℝ) (hρ : 0 < ρ) (e : ℕ → ℝ)
    (hb : ∀ n, Benchmark (r n) (s n) ρ (e n)) :
    let optimal := Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0)
    (Tendsto (fun n => ConvexLaw.gapTerm error (mode n) (r n) (s n) ρ (e n) (F n)) atTop (𝓝 0) ↔ optimal) ∧
    (optimal ↔ ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |f x| ≤ K*(1+x)) →
      Tendsto (fun n => ConvexLaw.active (s n) (mode n) (F n) f) atTop
        (𝓝 (sigmaLaw γ p (fun x => f (x/γ))))) := by
  exact ConvexLaw.one_density I J F r s mode γ p hg hp hr hs hk hγ hn hr' hs' hF he error ρ hρ e hb

theorem empirical_criterion
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    :
    let optimal := Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0)
    (optimal ↔ ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, ∀ x, 0 ≤ x → |f x| ≤ K) → ∀ ε : ℝ, 0<ε →
      Tendsto (fun n => Sampling.chance (s n) (mode n)
        (Sampling.deviationEvent (F n) f (sigmaLaw γ p (fun x => f (x/γ))) ε)) atTop (𝓝 0)) ∧
    (optimal → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, ∀ x, 0 ≤ x → |f x| ≤ K) → ∀ ε : ℝ, 0<ε →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, Sampling.chance (s n) (mode n)
        (Sampling.deviationEvent (F n) f (sigmaLaw γ p (fun x => f (x/γ))) ε) ≤
          Real.exp (-c*Fintype.card (I n))) := by
  exact Sampling.empirical_criterion I J F r s mode γ p hg hp hr hs hk hγ hn hr' hs' hF he

theorem distortion_obstruction
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (hF : ∀ n, PosDef (F n*(F n)ᴴ)) (hu : ∀ n i, ((F n)ᴴ*F n) i i=1)
    (hd : Tendsto (fun n => (diagCost (rowProjection (F n)) (r n) +
      offFourth (rowProjection (F n))) / Fintype.card (I n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 ≤ δ) (ht : δ < Sampling.threshold γ p) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      Sampling.chance (s n) (mode n) (Sampling.success (F n) δ) ≤ Real.exp (-c*Fintype.card (I n)) := by
  exact Sampling.subcritical I J F r s mode γ p hg hp hr hs hk hγ hn hr' hs' hF hu hd δ hδ ht

theorem binary_rates {R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ (m n : ℕ), 0 < m → 0 < n → (m:ℝ)/n ∈ Set.Icc δ (1-δ) →
      16*Real.sqrt n ≤ δ*n →
      ∃ F : Matrix (Fin m) (Fin n) ℂ,
      let γ := (m:ℝ)/n
      Binary.Circuit F (412*(1+Nat.log 2 n)*n) ∧ Binary.Circuit Fᴴ (412*(1+Nat.log 2 n)*n) ∧
      Binary.BinaryEntries m F ∧ (∀ j, (Fᴴ*F) j j = 1) ∧
      PosDef (F*Fᴴ) ∧ PosSemidef (((2:ℂ)*n/m) • 1 - F*Fᴴ) ∧
      (∃ i j : Fin n, i≠j ∧ ∀ l, F l i = F l j) ∧
      subframeLoss γ F ≤ B*(1525+16*Real.sqrt n) ∧
      ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark γ p ρ e →
        let D := A*(1525+16*Real.sqrt n)
        n*mmseGap p ρ e F ∈ Set.Icc 0 D ∧ n*capGap γ p ρ e F ∈ Set.Icc 0 D ∧
        ∀ k : ℕ, n*p=(k:ℝ) →
          n*|uniformErasure k ((Real.sqrt ρ:ℂ) • F) - (1-e)| ≤ D + 24*(1+R)/δ ∧
          n*|logLaw γ p e - uniformCapacity k F ρ| ≤ D + 24*(1+R)/δ := by
  exact Binary.rates hd hR

theorem noise_amplification (hd : 0 < δ) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I J : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (F : Matrix J I ℂ)
      (γ p : ℝ) (k : ℕ), γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) →
      (Fintype.card J:ℝ) = γ*Fintype.card I → Fintype.card I*p=(k:ℝ) →
      k<Fintype.card J → PosDef (F*Fᴴ) → (∀ i, (Fᴴ*F) i i=1) → Noise.Regular F k →
      0 ≤ Noise.excess F k ∧ subframeLoss γ F ≤ K*(Fintype.card I*Noise.excess F k + 49/p) := by
  exact Noise.stability hd

omit [DecidableEq κ] in
theorem duplicate_singular (F : Matrix κ ι ℂ) (h : ∃ i j, i≠j ∧ ∀ l, F l i = F l j)
    (k : ℕ) (hk : 2 ≤ k) (hn : k ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card=k ∧ (Noise.gram F S).det=0 := by
  exact Noise.duplicate F h k hk hn

theorem etf_reference {ρ : ℝ} (hr : 0 < ρ) : Benchmark (1/2) (1/2) ρ (Paley.success ρ) := by
  exact Paley.reference hr

theorem flow_roots (γ p : ℝ) (hg : 0 ≤ γ ∧ γ ≤ 1) (hp : 0 ≤ p) (hq : p < 1) :
    (∀ v : ℝ, 0 ≤ v → ∃! y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ Flow.Law γ p v y) ∧
    ∃ f : ℂ → ℂ, f 0 = γ ∧ ∀ u : ℂ, ‖u‖≤1/32 →
      AnalyticAt ℂ f u ∧ ‖f u‖ ≤ 2 ∧ Flow.Law γ p u (f u) ∧
      ∀ e : ℂ, ‖e‖ ≤ 2 → Flow.Law γ p u e → e = f u := by
  exact Flow.roots γ p hg hp hq

theorem flow_estimates (R a : ℝ) (hR : 0 ≤ R) (ha : a<1) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Mat I) (γ p : ℝ) (u e : ℂ),
      Pᴴ=P → P*P=P → 0<γ → γ<1 → 0 ≤ p → Flow.Law γ p u e →
      ((p ≤ a ∧ ∃ v y : ℝ, v ∈ Set.Icc (0:ℝ) R ∧ y ∈ Set.Icc (0:ℝ) 1 ∧ u=v ∧ e=y) ∨
       (p ≤ 1/2 ∧ ‖u‖≤1/32 ∧ ‖e‖≤2)) →
      (∀ b, IsUnit (Flow.base P u b)) ∧
      E p (fun b => Flow.loss (Flow.Y P u b) e b) ≤ K * Flow.reference P γ ∧
      Flow.reference P γ ≤ K * E p (fun b => Flow.loss (Flow.Y P u b) e b) ∧
      E p (fun b => Flow.variance (Flow.Y P u b) e b) ≤
        K * (diagCost P γ + p*‖u‖^2 * Flow.reference P γ) := by
  exact Flow.estimates R a hR ha

theorem flow_lower (R a δ : ℝ) (hd : 0 < δ) (ha : a<1) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Mat I) (γ p v y : ℝ),
      Pᴴ=P → P*P=P → p ∈ Set.Icc δ a → v ∈ Set.Icc δ R → y ∈ Set.Icc (0:ℝ) 1 →
      Flow.Law γ p v y → Flow.reference P γ ≤ K * E p (fun b => Flow.variance (Flow.Y P v b) y b) := by
  exact Flow.positive_lower R a δ hd ha

theorem operator_finite [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) (he : rt (Fᴴ*F) = Fintype.card ι)
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : Operator.Midpoint f) :
    sigmaLaw γ p (fun x => f (x/γ)) ≤ ConvexLaw.active p none F f := by
  exact Operator.finite_comparison F γ p hg hp hγ he f hc hf

theorem operator_limit
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r s : ℕ → ℝ) (mode : ℕ → Option ℕ)
    (γ p : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ n, s n ∈ Set.Ioo (0:ℝ) 1)
    (hk : ∀ n k, mode n=some k → (Fintype.card (I n):ℝ)*s n=k)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hn : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 γ)) (hs' : Tendsto s atTop (𝓝 p))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : Operator.Midpoint f)
    (ε : ℝ) (heps : 0 < ε) :
    ∀ᶠ n in atTop, sigmaLaw γ p (fun x => f (x/γ)) - ε ≤ ConvexLaw.active (s n) (mode n) (F n) f := by
  exact Operator.limit_comparison I J F r s mode γ p hg hp hr hs hk hγ hn hr' hs' he f hc hf ε heps

theorem unit_diagonal (F : Matrix κ ι ℂ) (γ : ℝ) (hg : 0 < γ) (hg' : γ ≤ 1)
    (h : PosDef (F*Fᴴ)) (hf : ∀ i, (Fᴴ*F) i i=1) :
    diagCost (rowProjection F) γ ≤ 4*deviation γ F := by
  exact diagonal_removal F γ hg hg' h hf

omit [DecidableEq ι] in
theorem trace_estimates (F : Matrix κ ι ℂ) (γ : ℝ) (hg : 0 < γ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ*F) = Fintype.card ι) :
    deviation γ F ≤ γ*traceDefect γ F ∧
      (γ*traceDefect γ F)^2 ≤ 4*Fintype.card κ*deviation γ F := by
  exact trace_bound F γ hg hγ he

theorem trace_equivalence
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r : ℕ → ℝ)
    (γ : ℝ) (hg : 0 < γ) (hr : ∀ n, 0 < r n)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hr' : Tendsto r atTop (𝓝 γ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n)) :
    Tendsto (fun n => deviation (r n) (F n) / Fintype.card (I n)) atTop (𝓝 0) ↔
    Tendsto (fun n => traceDefect (r n) (F n) / Fintype.card (I n)) atTop (𝓝 0) := by
  exact trace_limit I J F r γ hg hr hγ hr' he

theorem distortion_attainment (γ p δ : ℝ) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) γ)
    (hd : 0 ≤ δ) (ht : Sampling.threshold γ p < δ) :
    ∃ c : ℝ, 0<c ∧ ∀ m n k : ℕ → ℕ, (∀ i, 0 < m i) → (∀ i, m i ≤ n i) → (∀ i, k i ≤ n i) →
      Tendsto n atTop atTop → Tendsto (fun i => (m i:ℝ)/n i) atTop (𝓝 γ) →
      Tendsto (fun i => (k i:ℝ)/n i) atTop (𝓝 p) →
      ∃ F : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℂ,
        (∀ i, PosDef (F i*(F i)ᴴ) ∧ (∀ j, ((F i)ᴴ*F i) j j=1) ∧ (∀ j l, (F i j l).im=0)) ∧
        Tendsto (fun i => subframeLoss ((m i:ℝ)/n i) (F i)/n i) atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, Sampling.chance ((k i:ℝ)/n i) (some (k i)) (Sampling.success (F i) δ)ᶜ
          ≤ Real.exp (-c*n i) := by
  exact Haar.distortion γ p δ hg hp hd ht

theorem conjugate_gradient (F : Matrix κ ι ℂ) (K ρ : ℝ) (hk : 0 < K)
    (h : PosSemidef ((K:ℂ) • 1 - F*Fᴴ)) (hr : 0 ≤ ρ) (d : Bits ι) :
    let A := 1+(ρ:ℂ) • ConvexLaw.subgram F d
    A.PosDef ∧ (∀ x, CG.cost A x ∈ Set.Icc (CG.pair x x) ((1+ρ*K)*CG.pair x x)) ∧
    ∀ b : ι → ℂ, ∀ η : ℝ, 0<η → ∀ j : ℕ, 2*(1+ρ*K)*Real.log (1/η) ≤ j →
      CG.cost A (A⁻¹ *ᵥ b-(CG.run A b j).1) ≤ η^2 * CG.cost A (A⁻¹ *ᵥ b) := by
  exact CG.solve F K ρ hk h hr d

theorem noise_finite_optimum (F G : Matrix κ ι ℂ) (k : ℕ) (ρ : ℝ)
    (hr : 0 ≤ ρ) (hk : 0 < k) (hm : k ≤ Fintype.card κ) (hn : Fintype.card κ ≤ Fintype.card ι)
    (hu : ∀ i, (Fᴴ*F) i i=1) (hf : Noise.Regular F k) (hG : rt (Gᴴ*G) = Fintype.card ι) :
    uniformCapacity k G ρ - uniformCapacity k F ρ ≤ Noise.excess F k := by
  exact Noise.optimum F G k ρ hr hk hm hn hu hf hG

theorem legendre_rates {R : ℝ} (hd : 0 < δ) (hR : 0 < R) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ (N m d : ℕ) [Fact N.Prime], 2<N → 0<m → m≤N → d≤N →
      (m:ℝ)/(N+d) ∈ Set.Icc δ (1-δ) →
      let F := Legendre.frame N m d
      let n := (N:ℝ)+d
      let γ := (m:ℝ)/n
      let cost := 500*(1+Nat.log 2 (N+d))*(N+d)
      Binary.Circuit F cost ∧ Binary.Circuit Fᴴ cost ∧ PosSemidef (((4:ℂ)*(1+N)/m) • 1 - F*Fᴴ) ∧
      Binary.BinaryEntries m F ∧ (∀ j, (Fᴴ*F) j j = 1) ∧ PosDef (F*Fᴴ) ∧
      subframeLoss γ F ≤ B * Legendre.budget N d ∧
      ∀ p ρ e : ℝ, p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R → Benchmark γ p ρ e →
        let D := A * Legendre.budget N d
        n*mmseGap p ρ e F ∈ Set.Icc 0 D ∧ n*capGap γ p ρ e F ∈ Set.Icc 0 D ∧
        ∀ k : ℕ, n*p=(k:ℝ) →
          n*|uniformErasure k ((Real.sqrt ρ:ℂ) • F) - (1-e)| ≤ D + 24*(1+R)/δ ∧
          n*|logLaw γ p e - uniformCapacity k F ρ| ≤ D + 24*(1+R)/δ := by
  obtain ⟨B,A,hB,hA,h⟩ := Legendre.rates hd hR
  refine ⟨B,A,hB,hA,?_⟩
  intro N m d _ hN hm hm' hd' hg
  have h2 : (2:ZMod N) ≠ 0 := by
    have hh := ZMod.val_cast_of_lt hN
    norm_num at hh
    intro he
    rw [he,ZMod.val_zero] at hh
    omega
  have hq : ringChar (ZMod N) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  have hs := Legendre.speed hm' d
  exact ⟨hs,hs.adj,Legendre.operator h2 hq hm' hd',h N m d hN hm hm' hg⟩

end ManovaMoments
