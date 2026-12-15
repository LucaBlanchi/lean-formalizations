module

public import Matrices.ExceptionalCollision
public import Matrices.ExceptionalRegularBox

@[expose] public section

namespace Matrices
open Polynomial Finset

noncomputable def criticalRationalConstant (n : ℕ) (A : ℝ) :=
  (2*(n*(exceptionalRadius n A + exceptionalRadius n A))+2) *
  (2*((n:ℝ)^2*exceptionalRadius n A^2)+2)

theorem ExceptionalCentered.base {n : ℕ} (hn : 5 ≤ n) {A T : ℝ} (ha : 0 ≤ A)
    (ht : 1 ≤ T) {P : ℤ[X]} (h : ExceptionalCentered n A T P) :
    (verticalBase P).Monic ∧ (verticalBase P).natDegree = n ∧
    ∀ i ≤ n, |((verticalBase P).coeff i:ℝ)| ≤ A*T^(n-i) := by
  have hc : (C (P.coeff 0)).natDegree < P.natDegree := by rw [natDegree_C,h.degree]; omega
  refine ⟨?_,(natDegree_sub_eq_left_of_natDegree_lt hc).trans h.degree,?_⟩
  · rw [verticalBase,Monic,leadingCoeff_sub_of_degree_lt (degree_lt_degree hc),h.monic.leadingCoeff]
  intro i hi
  by_cases hz : i = 0
  · have := zero_le_one.trans ht
    simpa [verticalBase,hz] using (show 0 ≤ A*T^n by positivity)
  simpa only [verticalBase, coeff_sub,coeff_C,ite_eq_right hz,sub_zero] using h.coeff i hi

theorem exceptional_rational_count {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (φ : K →ₐ[ℚ] ℂ) {n : ℕ} (hn : 5 ≤ n)
    {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalCentered n A T P)
    (b : Bool) (hc : ∀ P ∈ S, RationalCollision K n b P) :
    (S.card:ℝ) ≤ (2*A+2)^n * criticalRationalConstant n A * T^(n*(n-1)/2-1) := by
  classical
  have ht0 := zero_le_one.trans ht
  let R := exceptionalRadius n A
  let L : ℝ := n*(R+R)
  let M : ℝ := (n:ℝ)^2*R^2
  have hR : 0 ≤ R := by unfold R exceptionalRadius; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  let d : ℕ := if b then 0 else 2
  refine exceptional_mask_count hn ha ht S h (rationalMask b) ?_ (k := 1+d) ?_
    (by change 0 ≤ (2*L+2)*(2*M+2); positivity) ?_
  · intro j hj
    rw [mem_Icc]
    cases b <;> simp [rationalMask] at hj <;> omega
  · cases b <;> simp [rationalMask,d] <;> omega
  intro U hu _ he
  choose u v s t hz hb hs ht' using fun P : ↥U => hc P (hu P.property)
  let w (P : ↥U) : ℤ := if b then 0 else t P
  let f (P : ↥U) := (s P,w P)
  have hi : Function.Injective f := by
    intro P Q heq
    have hs' : s P = s Q := congrArg Prod.fst heq
    have hw : w P = w Q := congrArg Prod.snd heq
    apply Subtype.ext
    apply critical_key_unique hn (hz P) (hz Q) (hb P) (hb Q) (by rw [hs,hs,hs']) _
      (he P P.property Q Q.property)
    intro hfalse
    simp [w,hfalse] at hw
    rw [ht',ht',hw]
  have hsize (P : ↥U) : ‖φ (u P)‖ ≤ R*T ∧ ‖φ (v P)‖ ≤ R*T := by
    obtain ⟨hm,hd,hc'⟩ := (h P (hu P.property)).base hn ha ht
    exact ⟨exceptional_critical_size φ (by omega : 2 ≤ n) _ hm hd ha ht hc' (hz P).left,
      exceptional_critical_size φ (by omega : 2 ≤ n) _ hm hd ha ht hc' (hz P).right⟩
  have h1 : ((univ.image s).card:ℝ) ≤ (2*L+2)*T := by
    refine le_trans (exceptional_integer_count _ (mul_nonneg hL ht0) ?_) (by linarith)
    intro z hZ
    obtain ⟨P,_,rfl⟩ := mem_image.mp hZ
    have hv := congrArg φ (hs P)
    rw [map_mul,map_natCast,map_add,map_intCast] at hv
    rw [← Complex.norm_intCast,← hv,norm_mul,Complex.norm_natCast]
    unfold L
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hsize P).1
      (hsize P).2)) (Nat.cast_nonneg _)).trans_eq (by ring)
  have h2 : ((univ.image w).card:ℝ) ≤ (2*M+2)*T^d := by
    refine le_trans (exceptional_integer_count _ (mul_nonneg hM (pow_nonneg ht0 d)) ?_)
      (by linarith [one_le_pow₀ (n := d) ht])
    intro z hZ
    obtain ⟨P,_,rfl⟩ := mem_image.mp hZ
    cases b
    · have hv := congrArg φ (ht' P)
      rw [map_mul,map_pow,map_natCast,map_mul,map_intCast] at hv
      change |(t P:ℝ)| ≤ M*T^2
      rw [← Complex.norm_intCast,← hv,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
      unfold M
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hsize P).1 (hsize P).2 (norm_nonneg _)
        (by positivity)) (by positivity)).trans_eq (by ring)
    simp [w,d,hM]
  have hv : univ.image f ⊆ (univ.image s) ×ˢ (univ.image w) := by
    intro z hZ
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hZ
    exact mem_product.mpr ⟨mem_image_of_mem _ hP,mem_image_of_mem _ hP⟩
  have he' := card_le_card hv
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,card_product] at he'
  refine le_trans (Nat.cast_le.mpr he') ?_
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) ht0)) ?_
  change _ ≤ (2*L+2)*(2*M+2)*T^(1+d)
  exact le_of_eq (by rw [pow_add,pow_one];ring)

end Matrices

namespace Matrices
open Polynomial Finset

theorem exceptional_degenerate_box {n : ℕ} (hn : 5 ≤ n) {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ S : Finset ℤ[X],
      (∀ P ∈ S, ExceptionalCentered n A T P) →
      (∀ P ∈ S, sieveResultant (exceptionalCritical n (verticalBase P)) = 0) →
      (S.card:ℝ) ≤ B*T^(n*(n-1)/2-1) := by
  classical
  let K := AlgebraicClosure ℚ
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let R := (2*A+2)^n * criticalRationalConstant n A
  let M := (2*A+2)^n * criticalPairBound n
  have hr : 0 < R := by unfold R criticalRationalConstant exceptionalRadius; positivity
  have hm : 0 ≤ M := by unfold M;positivity
  refine ⟨R+R+(M+M),by positivity,?_⟩
  intro T ht S h hq
  let U (b : Bool) := S.filter (RationalCollision K n b)
  let V (l : ℕ) := S.filter (fun P => HasCriticalPair ((verticalBase P).map (algebraMap ℤ K)) l)
  have he : S ⊆ U true ∪ U false ∪ (V 2 ∪ V 3) := by
    intro P hP
    obtain ⟨hm,hd,_⟩ := (h P hP).base hn ha ht
    obtain ⟨u,v,hv⟩ := exceptional_collision K (by omega : 2 ≤ n) _ hm hd (hq P hP)
    rcases exceptional_orbit _ hm hd hv with ⟨s,t,hs,ht⟩|⟨l,u',v',hl,hv',he,hw⟩
    · apply mem_union_left
      by_cases hh : u = v
      · exact mem_union_left _ (mem_filter.mpr ⟨hP,u,v,s,t,hv,by simp [hh],hs,ht⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hP,u,v,s,t,hv,by simp [hh],hs,ht⟩)
    · apply mem_union_right
      have hh := critical_pair_data hv hv' he hw
      rcases hl with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hP,hh⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hP,hh⟩)
  have hh := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hu (b : Bool) : ((U b).card:ℝ) ≤ R*T^(n*(n-1)/2-1) :=
    exceptional_rational_count φ hn ha ht _ (fun P hp => h P (mem_filter.mp hp).1) b
      (fun P hp => (mem_filter.mp hp).2)
  have hv (l : ℕ) (hl : l = 2 ∨ l = 3) : ((V l).card:ℝ) ≤ M*T^(n*(n-1)/2-1) :=
    exceptional_moving K hn hl ha ht _ (fun P hp => h P (mem_filter.mp hp).1)
      (fun P hp => (mem_filter.mp hp).2)
  refine (Nat.cast_le.mpr hh).trans ?_
  simp only [Nat.cast_add,add_mul]
  exact add_le_add (add_le_add (hu true) (hu false)) (add_le_add (hv 2 (.inl rfl)) (hv 3 (.inr rfl)))

end Matrices

namespace Matrices
open Polynomial Finset Real

/-- Uniform count of trace-zero primitive exceptional polynomials above
the discriminant cutoff. No genericity restriction on the critical values. -/
theorem exceptional_centered_box {n : ℕ} (hn : 5 ≤ n) {A ε δ : ℝ} (ha : 0 ≤ A)
    (he : 0 < ε) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ S : Finset ℤ[X],
      (∀ P ∈ S, ExceptionalCentered n A T P) →
      (∀ P ∈ S, ∃ D, ExceptionalPrimitive n D (verticalBase P) (P.coeff 0) ∧
        δ*T^(n-1) ≤ √D) →
      (S.card:ℝ) ≤ B * T^((n:ℝ)*(n-1)/2-1/2+ε) := by
  classical
  obtain ⟨U,hu,hU⟩ := exceptional_regular_box (by omega : 2 ≤ n) ha he hδ
  obtain ⟨V,hv,hV⟩ := exceptional_degenerate_box hn ha
  refine ⟨V+U,by positivity,?_⟩
  intro T ht S h hh
  have ht1 : 1 ≤ T := by linarith
  let q (P : ℤ[X]) := sieveResultant (exceptionalCritical n (verticalBase P)) = 0
  have hd := hV ht1 (S.filter q) (fun P hp => h P (mem_filter.mp hp).1)
    (fun P hp => (mem_filter.mp hp).2)
  have hr := hU ht (S.filter fun P => ¬q P) (by
    intro P hp
    obtain ⟨hP,hq⟩ := mem_filter.mp hp
    obtain ⟨D,hD,he⟩ := hh P hP
    exact ⟨D,⟨hD,(h P hP).coeff,hq⟩,he⟩)
  have he' : ((n*(n-1)/2-1:ℕ):ℝ) ≤ (n:ℝ)*(n-1)/2-1/2+ε := by
    have hne : 1 ≤ n*(n-1)/2 := by rw [← exceptional_exponent (by omega)];omega
    rw [Nat.cast_sub hne,Nat.cast_div n.even_mul_pred_self.two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    linarith
  have hpow := rpow_le_rpow_of_exponent_le ht1 he'
  rw [Real.rpow_natCast] at hpow
  have hsum := add_le_add (hd.trans (mul_le_mul_of_nonneg_left hpow hv.le)) hr
  rw [← Nat.cast_add,card_filter_add_card_filter_not,← add_mul] at hsum
  exact hsum

end Matrices

