module

public import Matrices.ExceptionalNorm

@[expose] public section

namespace Matrices
open Real Polynomial Finset

noncomputable def exceptionalSmallCost (n e : ℕ) (A T : ℝ) :=
  exceptionalPrefixConstant n A * (2 * exceptionalLogConstant (n-1) e) *
    T^(n*(n-1)/2-1) * (√(2*A+2) * √(T^n))

noncomputable def exceptionalLargeCost (n e : ℕ) (A T : ℝ) :=
  2 * exceptionalLogConstant (n-1) e * (√(2*A+2) * √T)

theorem exceptional_small_fibre {n e D : ℕ} (hn : 2 ≤ n) {A T X : ℝ}
    (ha : 0 ≤ A) (ht : 2 ≤ T) (S : Finset ℤ[X]) (hs : S.Nonempty)
    (h : ∀ P ∈ S, ExceptionalBox n A T D P)
    (hu : ∀ P ∈ S, ExceptionalScale n e A T D P)
    (hc : (exceptionalRadical n D:ℝ) ≤ T^(n-1))
    (hx : 0 < X) (hD : X ≤ √D) :
    (S.card:ℝ) ≤ (exceptionalSmallCost n e A T / (X*√(exceptionalRadical n D))) *
      exceptionalLoss n D T := by
  obtain ⟨P,hP⟩ := hs
  have ht1 : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hr := (h P hP).primitive.profile hn
  have hc' : 0 < exceptionalRadical n D :=
    prod_pos fun p hv => ((mem_exceptionalPrimes hr.positive.ne').mp hv).1.pos
  have hv := exceptional_small_normalized hn ha ht S ⟨P,hP⟩ h hu hc
  have hl := exceptional_small_length hn ha ht1 hc' hc
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans hv) (sqrt_nonneg _)) ?_
  rw [mul_assoc]
  have hL := exceptionalLogConstant_pos (n-1) e
  refine le_trans (mul_le_mul_of_nonneg_left hl ?_) ?_
  · unfold exceptionalPrefixConstant exceptionalLoss
    positivity
  unfold exceptionalSmallCost
  exact le_of_eq (by ring)

theorem exceptional_large_fibre {n e D : ℕ} (hn : 2 ≤ n) {A T : ℝ}
    (ha : 0 ≤ A) (ht : 2 ≤ T) (S : Finset ℤ[X]) (hs : S.Nonempty)
    (h : ∀ P ∈ S, ExceptionalBox n A T D P)
    (hu : ∀ P ∈ S, ExceptionalScale n e A T D P)
    (hc : T^(n-1) ≤ (exceptionalRadical n D:ℝ))
    (g : ℤ[X]) (hg : ∀ P ∈ S, verticalBase P = g) :
    (S.card:ℝ) ≤ exceptionalLargeCost n e A T * exceptionalLoss n D T := by
  obtain ⟨P,hP⟩ := hs
  have ht1 : 1 ≤ T := by linarith
  have hr := (h P hP).primitive.profile hn
  have hc' : 0 < exceptionalRadical n D :=
    prod_pos fun p hv => ((mem_exceptionalPrimes hr.positive.ne').mp hv).1.pos
  have hv (Q : ℤ[X]) (hQ : Q ∈ S) : verticalBase Q = verticalBase P :=
    (hg Q hQ).trans (hg P hP).symm
  have hh := exceptional_vertical_count hn (R := A*T^n) S (verticalBase P)
    (fun Q hQ => by rw [← hv Q hQ]; exact (h Q hQ).primitive)
    hv (fun Q hQ => by simpa using (h Q hQ).coeff 0 (Nat.zero_le _))
    (h P hP).regular ⟨P,hP⟩
  have hl := exceptional_large_length hn ha ht1 hc' hc
  have hL := exceptionalLogConstant_pos (n-1) e
  have hm : (1:ℝ) ≤ D.divisors.card := by
    exact_mod_cast (show 1 ≤ D.divisors.card from
      card_pos.mpr ⟨D,Nat.mem_divisors.mpr ⟨dvd_refl _,hr.positive.ne'⟩⟩)
  refine (hh.trans (hu P hP).vertical).trans ?_
  unfold exceptionalLargeCost exceptionalLoss
  rw [mul_right_comm _ (√(2*A+2) * √T)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by unfold exceptionalLossPower;omega))
      (sq_nonneg _)) (by positivity)) hl (by positivity) (by positivity)

end Matrices

namespace Matrices
open Real Polynomial Finset

structure ExceptionalConstants (n e : ℕ) (A ε C : ℝ) : Prop where
  positive : 0 < C
  scale : ∀ {T : ℝ}, 2 ≤ T → ∀ {D P}, ExceptionalBox n A T D P → ExceptionalScale n e A T D P
  loss : ∀ {T : ℝ}, 2 ≤ T → ∀ {M : ℕ}, 0 < M → (M:ℝ) ≤ T^e →
    ∀ {D : ℕ}, D ∣ M → (M.divisors.card:ℝ) * exceptionalLoss n D T ≤ C*T^ε

theorem exceptional_constants {n : ℕ} (hn : 2 ≤ n) {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ExceptionalConstants n e A ε C := by
  obtain ⟨e,hs⟩ := exceptional_uniform hn ha
  obtain ⟨C,hC,hu⟩ := exceptional_subpower (exceptionalLossPower n) e he
  exact ⟨e,C,hC,hs,hu⟩

theorem exceptional_small_bucket {n e : ℕ} (hn : 2 ≤ n) {A T X C ε : ℝ}
    (hc : ExceptionalConstants n e A ε C) (ha : 0 ≤ A) (ht : 2 ≤ T) (hx : 0 < X)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P)
    (hD : ∀ P ∈ S, X ≤ √(v P))
    {c : ℕ} (hr : ∀ P ∈ S, exceptionalRadical n (v P) = c)
    (hl : (c:ℝ) ≤ T^(n-1)) :
    (S.card:ℝ) ≤ (exceptionalSmallCost n e A T / (X*√c)) * (C*T^ε) := by
  have ht0 : 0 < T := by linarith
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  have hb : 0 ≤ exceptionalSmallCost n e A T / (X*√c) := by
    unfold exceptionalSmallCost exceptionalPrefixConstant
    positivity
  rcases S.eq_empty_or_nonempty with hS|⟨P,hP⟩
  · rw [hS,card_empty,Nat.cast_zero]; positivity
  have hh := (h P hP).primitive.profile hn
  have hp : 0 < c := by
    rw [← hr P hP]
    exact prod_pos fun p hv => ((mem_exceptionalPrimes hh.positive.ne').mp hv).1.pos
  have hs := (hc.scale ht (h P hP)).cbudget
  rw [hr P hP] at hs
  refine exceptional_budget_sum hC hc.loss ht
    (by unfold exceptionalBudget; positivity) hs S v ?_ hb ?_
  · intro Q hQ
    exact ((h Q hQ).primitive.profile hn).dvd_budget (dvd_of_eq (hr Q hQ))
  intro B hB hne D hD'
  obtain ⟨Q,hQ⟩ := hne
  have hEq : exceptionalRadical n D = c := by rw [← hD' Q hQ]; exact hr Q (hB hQ)
  have h' (R : ℤ[X]) (hR : R ∈ B) : ExceptionalBox n A T D R := hD' R hR ▸ h R (hB hR)
  rw [← hEq]
  exact exceptional_small_fibre hn ha ht B ⟨Q,hQ⟩ h' (fun R hR => hc.scale ht (h' R hR))
    (hEq.symm ▸ hl) hx (hD' Q hQ ▸ hD Q (hB hQ))

theorem exceptional_large_bucket {n e : ℕ} (hn : 2 ≤ n) {A T C ε : ℝ}
    (hc : ExceptionalConstants n e A ε C) (ha : 0 ≤ A) (ht : 2 ≤ T)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P)
    (hl : ∀ P ∈ S, T^(n-1) ≤ (exceptionalRadical n (v P):ℝ))
    (g : ℤ[X]) (hg : ∀ P ∈ S, verticalBase P = g) :
    (S.card:ℝ) ≤ exceptionalLargeCost n e A T * (C*T^ε) := by
  have ht0 : 0 < T := by linarith
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  have hb : 0 ≤ exceptionalLargeCost n e A T := by unfold exceptionalLargeCost;positivity
  rcases S.eq_empty_or_nonempty with hS|⟨P,hP⟩
  · rw [hS,card_empty,Nat.cast_zero]; positivity
  have hs := (hc.scale ht (h P hP)).qbudget
  have hq := Int.natAbs_pos.mpr (h P hP).regular
  rw [hg P hP] at hs hq
  refine exceptional_budget_sum hC hc.loss ht
    (by unfold exceptionalBudget; positivity) hs S v ?_ hb ?_
  · intro Q hQ
    have hu := ((h Q hQ).primitive.profile hn).mem_Q_budget (h Q hQ).regular
    rw [hg Q hQ] at hu
    exact (Nat.mem_divisors.mp hu).1
  intro B hB hne D hD'
  obtain ⟨Q,hQ⟩ := hne
  have h' (R : ℤ[X]) (hR : R ∈ B) : ExceptionalBox n A T D R := hD' R hR ▸ h R (hB hR)
  exact exceptional_large_fibre hn ha ht B ⟨Q,hQ⟩ h' (fun R hR => hc.scale ht (h' R hR))
    (hD' Q hQ ▸ hl Q (hB hQ)) g (fun R hR => hg R (hB hR))

end Matrices

namespace Matrices
open Real Polynomial Finset

lemma exceptional_sqrt_sum (N : ℕ) :
    (∑ j ∈ Icc 1 N, 1/√(j:ℝ)) ≤ 2*√(N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hp : (0:ℝ) < (↑(N+1:ℕ):ℝ) := by positivity
    have hs : √(N:ℝ) ≤ √((N+1:ℕ):ℝ) := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
    have hh : 1/√((N+1:ℕ):ℝ) ≤ 2*√((N+1:ℕ):ℝ)-2*√(N:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have he := sq_sqrt hp.le
      have hv := sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
      push_cast at *
      nlinarith [sq_nonneg (√((N:ℝ)+1)-√(N:ℝ))]
    linarith

lemma exceptional_vertical_card {n : ℕ} (hn : 2 ≤ n) {A T : ℝ} (ha : 0 ≤ A)
    (ht : 1 ≤ T) (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P) :
    ((S.image verticalBase).card:ℝ) ≤ (2*A+2)^(n-2) * T^(n*(n-1)/2-1) := by
  classical
  have ht0 := zero_le_one.trans ht
  have hg (g : ℤ[X]) (hg : g ∈ S.image verticalBase) :
      g.Monic ∧ g.natDegree = n ∧ g.coeff 0 = 0 ∧ g.coeff (n-1) = 0 ∧
        ∀ j < n, |(g.coeff (n-j):ℝ)| ≤ A*T^j := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hg
    obtain ⟨hm,hd,hz,ht,_⟩ := (h P hP).primitive
    refine ⟨hm,hd,hz,ht,fun j hj => ?_⟩
    have hh := (h P hP).coeff (n-j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj.le] at hh
    simpa only [verticalBase,coeff_sub,coeff_C,ite_eq_right (by omega : n-j ≠ 0),sub_zero] using hh
  let B (i : ℕ) := (2*A+2)*T^i
  have hB (i : ℕ) : 0 ≤ B i := by unfold B;positivity
  have he : (∏ i ∈ Icc 2 (n-1), B i)*1 = (2*A+2)^(n-2) * T^(n*(n-1)/2-1) := by
    unfold B
    rw [mul_one, prod_mul_distrib,prod_const,Nat.card_Icc,prod_pow_eq_pow_sum,
      Nat.sub_add_cancel (by omega : 1 ≤ n),← exceptional_exponent hn, Nat.add_sub_cancel]
  rw [← he]
  refine exceptional_prefix_count _ B hB zero_le_one ?_ ?_ 2 le_rfl hn _ (Subset.refl _) ?_
  · intro j _ hj U hu _
    have hh := exceptional_choices (c := 1) (by omega) (R := A*T^j)
      (U.image fun g => g.coeff (n-j)) (by
        intro z hz
        obtain ⟨g,hg',rfl⟩ := mem_image.mp hz
        exact (hg g (hu hg')).2.2.2.2 j hj)
    have hlen := exceptional_length_bound (one_le_pow₀ (n := j) ht) ha (Nat.zero_lt_one)
    rw [Nat.cast_one,min_eq_right (one_le_pow₀ ht),mul_one] at hlen
    refine hh.trans (le_trans ?_ hlen)
    exact mul_le_of_le_one_left (by positivity)
      (by exact_mod_cast card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _))
  · intro U hu hc
    apply Nat.cast_le_one.mpr
    refine card_le_one.mpr fun g h1 f h2 => ?_
    have he := verticalBase_eq g f (hg g (hu h1)).2.1 (hg f (hu h2)).2.1 (hc g h1 f h2)
    simpa [verticalBase,(hg g (hu h1)).2.2.1,(hg f (hu h2)).2.2.1] using he
  intro g h1 f h2 k hk
  obtain ⟨hm,hd,_,ht',_⟩ := hg g h1
  obtain ⟨hm',hd',_,ht'',_⟩ := hg f h2
  interval_cases k
  · rw [Nat.sub_zero, ← hd, ← leadingCoeff,hm.leadingCoeff,hd,← hd',← leadingCoeff,hm'.leadingCoeff]
  · exact ht'.trans ht''.symm

end Matrices

namespace Matrices
open Real Polynomial Finset

theorem exceptional_small_count {n e : ℕ} (hn : 2 ≤ n) {A T C ε δ : ℝ}
    (hc : ExceptionalConstants n e A ε C) (ha : 0 ≤ A) (ht : 2 ≤ T) (hδ : 0 < δ)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P)
    (hD : ∀ P ∈ S, δ*T^(n-1) ≤ √(v P))
    (hl : ∀ P ∈ S, (exceptionalRadical n (v P):ℝ) ≤ T^(n-1)) :
    (S.card:ℝ) ≤
      (exceptionalPrefixConstant n A * (2 * exceptionalLogConstant (n-1) e) *
        √(2*A+2) * (2*C)/δ) * (T^(n*(n-1)/2-1) * √T * T^ε) := by
  classical
  have ht0 : 0 < T := by linarith
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  let c (P : ℤ[X]) := exceptionalRadical n (v P)
  let N := ⌊T^(n-1)⌋₊
  let W := (exceptionalSmallCost n e A T / (δ*T^(n-1))) * (C*T^ε)
  have hw : 0 ≤ W := by unfold W exceptionalSmallCost exceptionalPrefixConstant; positivity
  have hs : ∀ P ∈ S, c P ∈ Icc 1 N := by
    intro P hP
    have hh := (h P hP).primitive.profile hn
    exact mem_Icc.mpr ⟨prod_pos fun p hv =>
      ((mem_exceptionalPrimes hh.positive.ne').mp hv).1.pos,Nat.le_floor (hl P hP)⟩
  have he := sum_fiberwise_of_maps_to (s := S) (t := Icc 1 N)
    (g := c) hs (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  refine le_trans (b := ∑ j ∈ Icc 1 N, W * (1/√(j:ℝ))) ?_ ?_
  · apply sum_le_sum
    intro j hj
    have hu : (j:ℝ) ≤ T^(n-1) :=
      (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity))
    refine le_trans (exceptional_small_bucket hn hc ha ht (by positivity : 0 < δ*T^(n-1))
      _ v (fun p hp => h p (mem_filter.mp hp).1) (fun p hp => hD p (mem_filter.mp hp).1)
      (fun p hp => (mem_filter.mp hp).2) hu) ?_
    unfold W
    exact le_of_eq (by ring)
  rw [← mul_sum]
  have hN : (N:ℝ) ≤ T^(n-1) := Nat.floor_le (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left ((exceptional_sqrt_sum N).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hN) (by norm_num))) hw) ?_
  have hpow : √(T^n) = √T * √(T^(n-1)) := by
    rw [← sqrt_mul ht0.le,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
  unfold W exceptionalSmallCost
  rw [hpow]
  have heq := sq_sqrt (show 0 ≤ T^(n-1) by positivity)
  apply le_of_eq
  field_simp
  ring_nf
  all_goals rw [heq]

theorem exceptional_large_count {n e : ℕ} (hn : 2 ≤ n) {A T C ε : ℝ}
    (hc : ExceptionalConstants n e A ε C) (ha : 0 ≤ A) (ht : 2 ≤ T)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ)
    (h : ∀ P ∈ S, ExceptionalBox n A T (v P) P)
    (hl : ∀ P ∈ S, T^(n-1) ≤ (exceptionalRadical n (v P):ℝ)) :
    (S.card:ℝ) ≤
      ((2*A+2)^(n-2) * (2 * exceptionalLogConstant (n-1) e) * √(2*A+2) * C) *
        (T^(n*(n-1)/2-1) * √T * T^ε) := by
  classical
  have ht0 : 0 < T := by linarith
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  refine le_trans (exceptional_fibres S verticalBase
    (L := exceptionalLargeCost n e A T * (C*T^ε)) ?_) ?_
  · intro g _
    exact exceptional_large_bucket hn hc ha ht _ v
      (fun p hp => h p (mem_filter.mp hp).1) (fun p hp => hl p (mem_filter.mp hp).1)
      g (fun p hp => (mem_filter.mp hp).2)
  refine le_trans (mul_le_mul_of_nonneg_right
    (exceptional_vertical_card hn ha (by linarith : 1 ≤ T) S v h)
    (by unfold exceptionalLargeCost; positivity)) ?_
  unfold exceptionalLargeCost
  exact le_of_eq (by ring)

end Matrices

namespace Matrices
open Real Polynomial Finset

/-- Uniform count in the weighted trace-zero box, for primitive proper
irreducibles with noncoincident critical values and field discriminant
at least δ² T^(2(n−1)). The only constants are the degree, the two
scale parameters and ε. -/
theorem exceptional_regular_box {n : ℕ} (hn : 2 ≤ n) {A ε δ : ℝ} (ha : 0 ≤ A)
    (he : 0 < ε) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ S : Finset ℤ[X],
      (∀ P ∈ S, ∃ D, ExceptionalBox n A T D P ∧ δ*T^(n-1) ≤ √D) →
      (S.card:ℝ) ≤ B * T^((n:ℝ)*(n-1)/2-1/2+ε) := by
  classical
  obtain ⟨e,C,hc⟩ := exceptional_constants hn ha he
  let U := exceptionalPrefixConstant n A * (2 * exceptionalLogConstant (n-1) e) *
    √(2*A+2) * (2*C)/δ
  let V := (2*A+2)^(n-2) * (2 * exceptionalLogConstant (n-1) e) * √(2*A+2) * C
  have hL := exceptionalLogConstant_pos (n-1) e
  have hC := hc.positive
  have hu : 0 ≤ U := by unfold U exceptionalPrefixConstant; positivity
  have hv : 0 < V := by unfold V; positivity
  refine ⟨U+V,by positivity,?_⟩
  intro T ht S h
  have ht0 : 0 < T := by linarith
  choose! v hb hd using h
  let small (P : ℤ[X]) := (exceptionalRadical n (v P):ℝ) ≤ T^(n-1)
  have hsmall := exceptional_small_count hn hc ha ht hδ (S.filter small) v
    (fun P hp => hb P (mem_filter.mp hp).1) (fun P hp => hd P (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have hlarge := exceptional_large_count hn hc ha ht (S.filter fun P => ¬ small P) v
    (fun P hp => hb P (mem_filter.mp hp).1) (fun _ hp => le_of_not_ge (mem_filter.mp hp).2)
  have hh := add_le_add hsmall hlarge
  rw [← Nat.cast_add,card_filter_add_card_filter_not,← add_mul] at hh
  have hexp : ((n*(n-1)/2-1:ℕ):ℝ)+1/2+ε = (n:ℝ)*(n-1)/2-1/2+ε := by
    have hne : 1 ≤ n*(n-1)/2 := by rw [← exceptional_exponent hn];omega
    rw [Nat.cast_sub hne,Nat.cast_div n.even_mul_pred_self.two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [← hexp,Real.rpow_add ht0,Real.rpow_add ht0, Real.rpow_natCast,← Real.sqrt_eq_rpow]
  exact hh

end Matrices
