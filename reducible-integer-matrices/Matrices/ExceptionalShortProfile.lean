module

public import Matrices.ExceptionalGenerator

@[expose] public section

namespace Matrices
open NumberField Module Polynomial MulAction Real
attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

variable {K : Type*} [Field K] [NumberField K]

theorem exceptional_minpoly_int {x : K} (hi : IsIntegral ℤ x) :
    (minpoly ℤ x).map (algebraMap ℤ ℚ) = minpoly ℚ x :=
  (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hi).symm

theorem exceptional_centered_trace {x : K} (h : ExceptionalShortest x)
    {n : ℕ} (hn : 0 < n) (hd : (minpoly ℚ x).natDegree = n) :
    (minpoly ℤ x).coeff (n-1) = 0 := by
  have he := h.centered
  rw [trace_eq_finrank_mul_minpoly_nextCoeff] at he
  have hv := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr finrank_pos.ne'))
  rw [nextCoeff,hd,ite_eq_right hn.ne', ← exceptional_minpoly_int h.integral,coeff_map] at hv
  simpa using hv

theorem exceptional_centered_minpoly {x : K} (h : ExceptionalShortest x)
    {n : ℕ} (hn : 0 < n) (hd : finrank ℚ K = n) (e : AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K)
    {T : ℝ} (ht : 0 ≤ T) (hb : house x ≤ T) :
    ExceptionalCentered n (2^n) T (minpoly ℤ x) := by
  let hi : Fact (Irreducible (minpoly ℚ x)) := ⟨minpoly.irreducible (.of_finite ℚ x)⟩
  have hd' : (minpoly ℚ x).natDegree = n :=
    (exceptional_root_degree _).symm.trans (e.toLinearEquiv.finrank_eq.trans hd)
  have he := exceptional_minpoly_int h.integral
  have hd'' := hd'
  rw [← he,(minpoly.monic h.integral).natDegree_map] at hd''
  exact ⟨minpoly.monic h.integral,hd'',exceptional_centered_trace h hn hd',
    fun k _ => by simpa only [hd''] using exceptional_vieta ht hb h.integral e k⟩

theorem exceptional_house_equiv {K' : Type*} [Field K'] [NumberField K']
    (e : K ≃ₐ[ℚ] K') (x : K) :
    house (e x) = house x := by
  refine le_antisymm (exceptional_house_iff.mpr fun φ =>
    norm_embedding_le_house x (φ.comp e.toRingEquiv.toRingHom)) ?_
  apply exceptional_house_iff.mpr
  intro φ
  have hh := norm_embedding_le_house (e x) (φ.comp e.symm.toRingEquiv.toRingHom)
  change ‖φ (e.symm (e x))‖ ≤ _ at hh
  rwa [e.symm_apply_apply] at hh

def ExceptionalLift (n : ℕ) (R r : ℝ) (P : ℚ[X]) (f : ℚ[X]) : Prop :=
  ∃ _hf : Fact (Irreducible P),
    let F := AdjoinRoot P
    finrank ℚ F = n ∧
    (∀ y : F, IsIntegral ℤ y → y ≠ 0 → Algebra.trace ℚ F y = 0 → r ≤ house y) ∧
    ∃ a : F, IsIntegral ℤ a ∧ house a ≤ R ∧ minpoly ℚ a = f

theorem exceptional_lift {n : ℕ} (hd : finrank ℚ K = n)
    {x : K} (h : ExceptionalShortest x) (e : AdjoinRoot (minpoly ℚ x) ≃ₐ[ℚ] K)
    {a : K} (hi : IsIntegral ℤ a) {R r : ℝ} (hb : house a ≤ R) (hr : r ≤ house x) :
    ExceptionalLift n R r ((minpoly ℤ x).map (algebraMap ℤ ℚ)) (minpoly ℚ a) := by
  rw [exceptional_minpoly_int h.integral]
  let hf : Fact (Irreducible (minpoly ℚ x)) := ⟨minpoly.irreducible (.of_finite ℚ x)⟩
  refine ⟨hf, e.toLinearEquiv.finrank_eq.trans hd, ?_, e.symm a,?_,?_,?_⟩
  · intro y hy hn ht
    rw [← exceptional_house_equiv e y]
    apply hr.trans; exact h.minimum (e y) (hy.map (e.toRingEquiv.toRingHom.toIntAlgHom))
      (by simpa using e.injective.ne hn)
      (by rw [Algebra.trace_eq_of_algEquiv]; exact ht)
  · exact hi.map e.symm.toRingEquiv.toRingHom.toIntAlgHom
  · exact (exceptional_house_equiv e.symm a).le.trans hb
  · exact minpoly.algHom_eq e.symm.toAlgHom e.symm.injective _

end Matrices

namespace Matrices
open NumberField Module Polynomial Finset
attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_trace_pack {K : Type*} [Field K] [NumberField K]
    {I : Type*} [Fintype I] (x : I → 𝓞 K)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hx : Function.Injective x) (hb : ∀ i, house (x i : K) ≤ R)
    (hl : ∀ y : K, IsIntegral ℤ y → y ≠ 0 → Algebra.trace ℚ K y = 0 → r ≤ house y) :
    (Fintype.card I:ℝ) ≤ (2*(finrank ℚ K * R)+2)*(1+2*R/r)^finrank ℚ K := by
  classical
  let t (i : I) := Algebra.trace ℤ (𝓞 K) (x i)
  have hc := exceptional_integer_count (univ.image t) (R := finrank ℚ K * R) (by positivity)
    (by rintro _ h;obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact (exceptional_house_trace (x i)).trans (mul_le_mul_of_nonneg_left (hb i) (by positivity)))
  rw [← card_univ]
  refine le_trans (exceptional_fibres univ t ?_) (mul_le_mul_of_nonneg_right hc (by positivity))
  intro z _
  let S := univ.filter (fun i => t i = z)
  rw [← Fintype.card_coe]
  apply exceptional_house_pack hr hR (fun i : S => (x i : K)) (fun i => hb i)
  intro i j hij
  refine hl _ ((x i).property.sub (x j).property) (sub_ne_zero.mpr ?_) ?_
  · exact (RingOfIntegers.coe_injective.comp hx).ne (Subtype.val_injective.ne hij)
  · have ht : t i = t j := (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
    rw [map_sub,←Algebra.coe_trace_int,←Algebra.coe_trace_int]
    unfold t at ht
    rw [ht,sub_self]

theorem exceptional_pack_lifts {n : ℕ} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    {P : ℤ[X]} (S : Finset ℚ[X]) (h : ∀ f ∈ S, ExceptionalLift n R r (P.map (algebraMap ℤ ℚ)) f) :
    (S.card:ℝ) ≤ (2*(n*R)+2)*(1+2*R/r)^n := by
  classical
  rcases S.eq_empty_or_nonempty with h0|⟨f,hf⟩
  · rw [h0,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hi,hd,hl,_⟩ := h f hf
  let K := AdjoinRoot (P.map (algebraMap ℤ ℚ))
  have he (g : S) : ∃ a : 𝓞 K, house (a : K) ≤ R ∧ minpoly ℚ (a : K) = g.val := by
    obtain ⟨_,_,_,a,hi',ha,hg⟩ := h g g.property
    exact ⟨⟨a,hi'⟩,ha,hg⟩
  choose x hx hv using he
  have hx' : Function.Injective x := by
    intro i j hij
    apply Subtype.ext
    rw [← hv, ← hv,hij]
  have hu := exceptional_trace_pack x hR hr hx' hx hl
  change finrank ℚ K = n at hd
  rwa [hd,Fintype.card_coe] at hu

end Matrices

namespace Matrices
open NumberField Module Polynomial MulAction Real
attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

variable {f : ℚ[X]} [hf : Fact (Irreducible f)]

theorem exceptional_short_profile {n : ℕ} (hn : 5 ≤ n) (hm : f.Monic) (hd : f.natDegree = n)
    (hu : finrank ℚ f.SplittingField < n.factorial)
    (hp : IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField))
    {x : AdjoinRoot f} (h : ExceptionalShortest x)
    {r : ℝ} (hr : 1 ≤ r) (hl : r ≤ house x) (hb : house x ≤ 2*r) :
    let P := minpoly ℤ x
    ExceptionalCentered n (2^n) (2*r) P ∧
    ∃ D, ExceptionalPrimitive n D (verticalBase P) (P.coeff 0) ∧
      (exceptionalCutoff n / 2^(n-1))*(2*r)^(n-1) ≤ √D := by
  have hi : IsGalois ℚ f.SplittingField := {}
  obtain ⟨hg,⟨e⟩⟩ := exceptional_generator_equiv h (exceptional_embedding_card f) hp
  have he := (exceptional_root_degree f).trans hd
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hc := exceptional_centered_minpoly h (by omega : 0 < n) he e (by positivity) hb
  have hd' := hc.base hn (by positivity) (by linarith)
  obtain ⟨a⟩ := exceptional_split_equiv hm (minpoly.monic (.of_finite ℚ x)) e.symm
  refine ⟨hc, (discr (AdjoinRoot f)).natAbs,⟨hd'.1,hd'.2.1,by simp [verticalBase],?_,
    minpoly ℚ x,hg,?_,?_,exceptional_preprimitive_transfer e.symm a hp,?_⟩,?_⟩
  · rw [verticalBase,coeff_sub,coeff_C,ite_eq_right (by omega : n-1 ≠ 0),sub_zero]; exact hc.traceZero
  · rw [verticalBase_recover]; exact exceptional_minpoly_int h.integral
  · rw [discr_eq_discr_of_algEquiv _ e]
  · intro hfull
    have hh := exceptional_full_order hfull
    rw [←a.toLinearEquiv.finrank_eq] at hh
    exact (not_le_of_gt hu) hh
  · rw [mul_pow,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hl _)
      (exceptionalCutoff_pos (by omega : 2 ≤ n)).le).trans (exceptional_minimum (by omega) he h)

end Matrices

namespace Matrices
open Real Finset

theorem exceptional_dyadic {I : Type*} (w : I → ℝ) (S : Finset I)
    {R C d : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ C)
    (hl : ∀ i ∈ S, 1 ≤ w i)
    (hs : ∀ r : ℝ, 1 ≤ r → r ≤ R → ∀ A : Finset I, A ⊆ S →
      (∀ i ∈ A, r ≤ w i ∧ w i ≤ 2*r) → (A.card:ℝ) ≤ C*r^d)
    (hr : 1 ≤ R) (hu : ∀ i ∈ S, w i ≤ R) :
    (S.card:ℝ) ≤ 2*C*R^d := by
  classical
  have hh (k : ℕ) (T : ℝ) (ht : 1 ≤ T) (ht' : T ≤ R) (htk : T ≤ k)
      (A : Finset I) (ha : A ⊆ S) (hx : ∀ i ∈ A, w i ≤ T) :
      (A.card:ℝ) ≤ 2*C*T^d := by
    induction k generalizing T A with
    | zero => norm_num at htk;linarith
    | succ k ih =>
      have ht0 : 0 < T := by linarith
      by_cases h : T ≤ 2
      · have hb := hs 1 le_rfl hr A ha (fun i hi => ⟨hl i (ha hi),by linarith [hx i hi]⟩)
        rw [Real.one_rpow,mul_one] at hb
        exact hb.trans (le_trans (by linarith : C ≤ 2*C)
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ht (by linarith))))
      have h := lt_of_not_ge h
      have ht2 : 1 ≤ T/2 := by linarith
      have hh := hs (T/2) ht2 (by linarith) (A.filter fun i => T/2 ≤ w i)
        (fun _ hi => ha (mem_filter.mp hi).1)
        (fun i hi => ⟨(mem_filter.mp hi).2,by linarith [hx i (mem_filter.mp hi).1]⟩)
      have hh' := ih _ ht2 (by linarith) (by push_cast at htk;linarith)
        (A.filter fun i => ¬T/2 ≤ w i) (fun _ hi => ha (mem_filter.mp hi).1)
        (fun i hi => le_of_not_ge (mem_filter.mp hi).2)
      have hs' := add_le_add hh hh'
      rw [← Nat.cast_add,card_filter_add_card_filter_not] at hs'
      have hpow : 2 * (T/2)^d ≤ T^d := by
        rw [Real.div_rpow ht0.le (by norm_num),←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by norm_num) hd) (by positivity)
      nlinarith only [hs',mul_le_mul_of_nonneg_left hpow hc,
        mul_nonneg hc (Real.rpow_nonneg (by positivity : 0 ≤ T/2) d)]
  exact hh ⌈R⌉₊ R hr le_rfl (Nat.le_ceil _) S (Subset.refl _) hu

end Matrices
