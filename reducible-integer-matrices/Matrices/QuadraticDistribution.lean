module

public import Matrices.QuadraticMain

@[expose] public section


namespace Matrices
open Real Filter Finset
open scoped Topology
noncomputable section

def empiricalHeight {I : Type*} [Fintype I] (H : I → ℝ) (x : ℝ) :=
  ((univ.filter fun p => H p ≤ x).card : ℝ) / Fintype.card I

def sumOutliers {I : Type*} [Fintype I] (H H' : I → ℝ) (m δ : ℝ) :=
  ((univ.filter fun p => δ ≤ |H p + H' p - m|).card : ℝ) / Fintype.card I

theorem empirical_complement {I : Type*} [Fintype I] [Nonempty I] (H : I → ℝ)
    (τ : I ≃ I) (x m : ℝ) {δ : ℝ} (_hd : 0 < δ) :
    1-empiricalHeight H (m-x+δ)-sumOutliers H (H ∘ τ) m δ ≤ empiricalHeight H x ∧
    empiricalHeight H x ≤ 1-empiricalHeight H (m-x-δ)+sumOutliers H (H ∘ τ) m δ := by
  classical
  let P (x : ℝ) := univ.filter (fun i => H i ≤ x)
  let Q (x : ℝ) := univ.filter (fun i => H (τ i) ≤ x)
  let E := univ.filter (fun i => δ ≤ |H i + H (τ i) - m|)
  have he (z) : (Q z).card = (P z).card := by
    refine card_bij (fun i _ => τ i) (fun i hi => by simpa [Q,P] using hi)
      (fun i _ j _ he => τ.injective he) ?_
    intro i hi
    exact ⟨τ.symm i,by simpa [P,Q] using hi,τ.apply_symm_apply _⟩
  have hn : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he' (z) : empiricalHeight H z = ((P z).card : ℝ) / Fintype.card I := rfl
  have hE : sumOutliers H (H ∘ τ) m δ = (E.card : ℝ) / Fintype.card I := rfl
  rw [hE,he',he',he']
  constructor
  · have hs : univ ⊆ P x ∪ Q (m-x+δ) ∪ E := by
      intro i _
      simp only [P,Q,E,mem_union,mem_filter,mem_univ,true_and]
      by_cases h : H i ≤ x
      · exact .inl (.inl h)
      by_cases h' : H (τ i) ≤ m-x+δ
      · exact .inl (.inr h')
      exact .inr ((show δ ≤ H i + H (τ i)-m by linarith).trans (le_abs_self _))
    have hh := (card_le_card hs).trans (card_union_le _ _)
    have h := hh.trans (Nat.add_le_add_right (card_union_le _ _) _)
    rw [card_univ,he] at h
    have hh' : (Fintype.card I : ℝ) ≤ (P x).card + ((P (m-x+δ)).card:ℝ) + E.card :=
      by exact_mod_cast h
    field_simp
    linarith
  · have hs : P x ∩ Q (m-x-δ) ⊆ E := by
      intro i hi
      obtain ⟨h,h'⟩ := mem_inter.mp hi
      have hh := (mem_filter.mp h).2
      have hh' := (mem_filter.mp h').2
      exact mem_filter.mpr ⟨mem_univ _,(show δ ≤ -(H i + H (τ i)-m) by linarith).trans
        (neg_le_abs _)⟩
    have h := (card_union_add_card_inter (P x) (Q (m-x-δ))).symm.trans_le
      (Nat.add_le_add (card_le_univ _) (card_le_card hs))
    rw [he] at h
    have hh' : ((P x).card:ℝ) + (P (m-x-δ)).card ≤ (Fintype.card I:ℝ) + E.card :=
      by exact_mod_cast h
    field_simp
    linarith

end
end Matrices
namespace Matrices
open Real Filter Finset
open scoped Topology
noncomputable section

theorem extend_uniform_cdf {l : ℝ} (hl : 0 < l) (F : ℝ → ℝ → ℝ)
    (hb : ∀ᶠ T in atTop, Monotone (F T) ∧ ∀ x, F T x ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ x, 0 < x → x ≤ l → Tendsto (fun T => F T x) atTop (𝓝 (x/(2*l))))
    (he : ∀ x δ, 0 < δ → ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ T in atTop,
      1-F T (2*l-x+δ)-E T ≤ F T x ∧ F T x ≤ 1-F T (2*l-x-δ)+E T)
    (x : ℝ) :
    Tendsto (fun T => F T x) atTop (𝓝 (min 1 (max 0 (x/(2*l))))) := by
  have hh : 0 < 2*l := by positivity
  have hmid (y : ℝ) (hy : 0 < y) (hy' : y < 2*l) :
      Tendsto (fun T => F T y) atTop (𝓝 (y/(2*l))) := by
    by_cases h : y ≤ l
    · exact hf y hy h
    have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ 0 < 2*l-y-δ ∧ 2*l-y+δ ≤ l := by
      filter_upwards [show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin,
        (eventually_lt_nhds (show 0 < 2*l-y by linarith)).filter_mono nhdsWithin_le_nhds,
        (eventually_lt_nhds (show 0 < y-l by linarith)).filter_mono nhdsWithin_le_nhds]
        with δ hd ha hc
      exact ⟨hd,by linarith,by linarith⟩
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hc : ContinuousAt (fun δ => 1-(2*l-y+δ)/(2*l)-(0:ℝ)) 0 := by fun_prop
      have hx : a < 1-(2*l-y+0)/(2*l)-(0:ℝ) := ha.trans_eq (by field_simp;ring)
      obtain ⟨δ,⟨hd,h₁,h₂⟩,hδ⟩ := (hu.and ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds hx))).exists
      obtain ⟨E,hE,hf'⟩ := he y δ hd
      have hm := ((hf (2*l-y+δ) (by linarith) h₂).const_sub 1).sub hE
      filter_upwards [hm.eventually (lt_mem_nhds hδ),hf'] with T ht hT
      exact lt_of_lt_of_le ht hT.1
    · intro a ha
      have hc : ContinuousAt (fun δ => 1-(2*l-y-δ)/(2*l)+(0:ℝ)) 0 := by fun_prop
      have hx : 1-(2*l-y-0)/(2*l)+(0:ℝ) < a := lt_of_eq_of_lt (by field_simp;ring) ha
      obtain ⟨δ,⟨hd,h₁,h₂⟩,hδ⟩ := (hu.and ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds hx))).exists
      obtain ⟨E,hE,hf'⟩ := he y δ hd
      have hm := ((hf (2*l-y-δ) h₁ (by linarith)).const_sub 1).add hE
      filter_upwards [hm.eventually (gt_mem_nhds hδ),hf'] with T ht hT
      exact lt_of_le_of_lt hT.2 ht
  by_cases hx : 0 < x
  · rw [max_eq_right (div_pos hx hh).le]
    by_cases hy : x < 2*l
    · rw [min_eq_right ((div_lt_one hh).mpr hy).le]
      exact hmid x hx hy
    rw [min_eq_left ((one_le_div hh).mpr (le_of_not_gt hy))]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      let y := (1+max 0 a)/2 * (2*l)
      have hm : max 0 a < 1 := max_lt zero_lt_one ha
      have h0 := le_max_left (0:ℝ) a
      have h1 := le_max_right (0:ℝ) a
      have hp : 0 < y := mul_pos (by linarith) hh
      have hy' : y < 2*l := mul_lt_of_lt_one_left hh (by linarith)
      have hy0 : a < y/(2*l) := by unfold y;rw [mul_div_cancel_right₀ _ hh.ne'];linarith
      filter_upwards [hb,(hmid y hp hy').eventually (lt_mem_nhds hy0)] with T ht hT
      exact lt_of_lt_of_le hT (ht.1 (hy'.le.trans (le_of_not_gt hy)))
    · intro a ha
      exact hb.mono (fun T ht => lt_of_le_of_lt (ht.2 x).2 ha)
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hh.le),min_eq_right zero_le_one]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact hb.mono (fun T ht => lt_of_lt_of_le ha (ht.2 x).1)
    · intro a ha
      let y := min a 1/2 * (2*l)
      have hm : 0 < min a 1 := lt_min ha zero_lt_one
      have h0 := min_le_left a (1:ℝ)
      have h1 := min_le_right a (1:ℝ)
      have hp : 0 < y := mul_pos (by linarith) hh
      have hy' : y < 2*l := mul_lt_of_lt_one_left hh (by linarith)
      have hy0 : y/(2*l) < a := by unfold y;rw [mul_div_cancel_right₀ _ hh.ne'];linarith
      filter_upwards [hb,(hmid y hp hy').eventually (gt_mem_nhds hy0)] with T ht hT
      exact lt_of_le_of_lt (ht.1 ((le_of_not_gt hx).trans hp.le)) hT

end
end Matrices

namespace Matrices
open Real Filter Finset
open scoped Topology
noncomputable section

variable {l : ℕ}

def heightLog (hl : 2 ≤ l) (b : Body) (T : ℝ) (p : quadraticIncidences hl b T) :=
  log (rationalHeight p.val.2) / log T

def quadraticCDF (hl : 2 ≤ l) (b : Body) (T : ℝ) : ℝ → ℝ :=
  empiricalHeight (heightLog hl b T)

theorem quadraticCDF_eq (hl : 2 ≤ l) (b : Body) {T : ℝ} (ht : 1 < T) (x : ℝ) :
    quadraticCDF hl b T x = (quadraticIncidenceCount l b T (T^x) : ℝ) /
      (quadraticIncidences hl b T).card := by
  classical
  rw [quadraticCDF,empiricalHeight,Fintype.card_coe,quadraticIncidenceCount_eq hl]
  congr 2
  have he (p : quadraticIncidences hl b T) :
      heightLog hl b T p ≤ x ↔ rationalHeight p.val.2 ≤ T^x := by
    rw [heightLog,div_le_iff₀ (log_pos ht),← log_le_log_iff (rationalHeight_pos _)
      (rpow_pos_of_pos (zero_lt_one.trans ht) x), log_rpow (zero_lt_one.trans ht)]
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
  · intro i hi
    exact mem_filter.mpr ⟨i.property,(he i).mp (mem_filter.mp hi).2⟩
  · intro p hp
    let i : quadraticIncidences hl b T := ⟨p,(mem_filter.mp hp).1⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(he i).mpr (mem_filter.mp hp).2⟩,rfl⟩

theorem quadratic_cdf_small (hl : 2 ≤ l) (b : Body) {x : ℝ} (hx : 0 < x) (hxl : x ≤ l) :
    Tendsto (fun T => quadraticCDF hl b T x) atTop (𝓝 (x/(2*l))) := by
  have hd := quadraticDensity_pos hl b
  have hh := quadratic_incidence_limit hl b hx hxl zero_lt_one
  have ht := hh.div (quadratic_total_limit hl b) (by positivity)
  rw [show (quadraticDensity l b*x) / (2*(quadraticDensity l b*l)) = x/(2*l) by
    field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hs : 0 < quadraticScale l T :=
    mul_pos (pow_pos (zero_lt_one.trans hT) _) (log_pos hT)
  rw [Pi.div_apply,quadraticCDF_eq hl b hT,one_mul,div_div_div_cancel_right₀ hs.ne']

theorem height_symmetric (hl : 2 ≤ l) (b : Body) (T : ℝ) :
    ∃ (H' : quadraticIncidences hl b T → ℝ),
      (∀ p, ∃ f g, quadraticPrimary p.val f g ∧
        H' p = log (rationalHeight (LinearMap.ker (Polynomial.aeval p.val.1.toLin' g))) / log T) ∧
      ∀ x, empiricalHeight H' x = quadraticCDF hl b T x := by
  classical
  obtain ⟨τ,f,g,h,hτ⟩ := quadratic_partner hl b T
  refine ⟨heightLog hl b T ∘ τ,fun p => ⟨f p,g p,h p,?_⟩,?_⟩
  · rw [Function.comp_apply,heightLog,hτ,quadraticPrimary_height (h p)]
  · intro x
    unfold quadraticCDF empiricalHeight
    congr 2
    refine card_bij (fun i _ => τ i) (fun i hi => by simpa using hi)
      (fun i _ j _ he => τ.injective he) ?_
    intro i hi
    exact ⟨τ.symm i,by simpa using hi,τ.apply_symm_apply _⟩

end
end Matrices
namespace Matrices
open Real Filter Finset
open scoped Topology
noncomputable section

def HeightPartner {l : ℕ} (hl : 2 ≤ l) (b : Body) (T : ℝ)
    (τ : quadraticIncidences hl b T ≃ quadraticIncidences hl b T) :=
  ∀ p, ∃ f g, quadraticPrimary p.val f g ∧ (τ p).val = transposePair p.val f

theorem heightPartner_exists {l : ℕ} (hl : 2 ≤ l) (b : Body) (T : ℝ) :
    ∃ τ, HeightPartner hl b T τ := by
  obtain ⟨τ,f,g,h,hτ⟩ := quadratic_partner hl b T
  exact ⟨τ,fun p => ⟨f p,g p,h p,hτ p⟩⟩

theorem height_sum_limit {l : ℕ} (hl : 2 ≤ l) (b : Body)
    {τ : ∀ T, quadraticIncidences hl b T ≃ quadraticIncidences hl b T}
    (hτ : ∀ T, HeightPartner hl b T (τ T)) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun T => sumOutliers (heightLog hl b T) (heightLog hl b T ∘ τ T) (2*l) δ)
      atTop (𝓝 0) := by
  classical
  obtain _|j := l
  · omega
  let l := j+1
  let K := kernelProductConstant (2+l) 2 l
  have hk : 0 < K := zero_lt_one.trans_le (one_le_kernelProductConstant ..)
  have hc := quadraticDensity_pos hl b
  have ho := (lowHeight_isLittleO 1 j b hd).tendsto_div_nhds_zero
  have h := ho.div (quadratic_total_limit hl b) (by positivity)
  rw [zero_div] at h
  refine squeeze_zero' (Eventually.of_forall fun T => by unfold sumOutliers;positivity) ?_ h
  filter_upwards [eventually_gt_atTop (1:ℝ),lowHeight_decay 1 j b hd zero_lt_one,
    ((tendsto_rpow_atTop hd).eventually (eventually_gt_atTop K))] with T ht hfin hT
  have ht0 := zero_lt_one.trans ht
  have ht' := log_pos ht
  have hs : 0 < quadraticScale l T := mul_pos (pow_pos ht0 _) ht'
  change _ ≤ (_ / quadraticScale l T) / (_ / quadraticScale l T)
  rw [div_div_div_cancel_right₀ hs.ne',sumOutliers,Fintype.card_coe]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [Set.ncard_eq_toFinset_card _ hfin.1]
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro p hp
  obtain ⟨f,g,hfg,he⟩ := hτ T p
  have hm := quadraticPrimary_product hl ht0.le p.property hfg
  rw [← he] at hm
  let Z := rationalHeight p.val.2 * rationalHeight ((τ T) p).val.2
  have hz : 0 < Z := mul_pos (rationalHeight_pos _) (rationalHeight_pos _)
  have hlarge : Z < T^(2*(l:ℝ)+δ) := by
    refine hm.trans_lt ?_
    rw [rpow_add ht0,show 2*(l:ℝ) = ((2*l:ℕ):ℝ) by push_cast; rfl,
      rpow_natCast,mul_comm _ (T^δ)]
    exact mul_lt_mul_of_pos_right hT (pow_pos ht0 _)
  have hsmall : Z ≤ lowOrderCutoff 1 j T δ := by
    have hh := (mem_filter.mp hp).2
    simp only [Function.comp_apply,heightLog,← add_div,
      ← log_mul (rationalHeight_pos _).ne' (rationalHeight_pos _).ne'] at hh
    change δ ≤ |log Z / log T - 2*(l:ℝ)| at hh
    have hg := log_lt_log hz hlarge
    rw [log_rpow ht0] at hg
    have hm : log Z / log T < 2*(l:ℝ)+δ := (div_lt_iff₀ ht').mpr hg
    have hn : log Z / log T ≤ 2*(l:ℝ)-δ := by
      rcases le_abs.mp hh with h|h <;> linarith
    apply (log_le_log_iff hz (rpow_pos_of_pos ht0 _)).mp
    rw [log_rpow ht0]
    convert (div_le_iff₀ ht').mp hn using 2
    unfold l
    push_cast
    ring
  unfold Z at hsmall
  rw [he,quadraticPrimary_height hfg] at hsmall
  obtain ⟨hf,hg,_,_,hp,hd,hl',hh,hW⟩ := hfg
  rw [Set.Finite.coe_toFinset]
  exact ⟨((mem_quadraticIncidences hl).mp p.property).1,
    f,g,hf,hg,hp,hd,hl',hh,hW,hsmall⟩

theorem quadratic_height_distribution {l : ℕ} (hl : 2 ≤ l) (b : Body) (x : ℝ) :
    Tendsto (fun T => quadraticCDF hl b T x) atTop (𝓝 (min 1 (max 0 (x/(2*l))))) := by
  choose τ hτ using heightPartner_exists hl b
  apply extend_uniform_cdf (l := (l:ℝ)) (by positivity) (quadraticCDF hl b) ?_
    (fun _ hx hxl => quadratic_cdf_small hl b hx hxl) _ x
  · filter_upwards [quadratic_total_pos hl b] with T ht
    unfold quadraticCDF empiricalHeight
    constructor
    · intro a c h
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans h⟩))) (by positivity)
    · intro y
      exact ⟨by positivity,div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _))
        (by positivity)⟩
  · intro y δ hd
    refine ⟨_,height_sum_limit hl b hτ hd,?_⟩
    filter_upwards [quadratic_total_pos hl b] with T ht
    have : Nonempty (quadraticIncidences hl b T) := Fintype.card_pos_iff.mp
      (by rw [Fintype.card_coe];exact ht)
    exact empirical_complement _ (τ T) y _ hd

end
end Matrices
