module

public import Matrices.ExceptionalQ
public import Mathlib.Algebra.MvPolynomial.Eval
public import Matrices.ExceptionalFibreCount
public import Matrices.ExceptionalFixed
public import Matrices.PrescribedSubpower

@[expose] public section

namespace Matrices
open Polynomial Finset

theorem exceptional_mv_bound {ι : Type*} (P : MvPolynomial ι ℤ)
    (n : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ e : ℕ, ∀ {T : ℝ}, 1 ≤ T → ∀ v : ι → ℤ,
      (∀ i, |(v i:ℝ)| ≤ A*T^n) → |(MvPolynomial.eval v P:ℝ)| ≤ B*T^e := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|(a:ℝ)|+1,by positivity,0,fun _ _ _ => ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨B,hb,d,hd⟩ := hp
    obtain ⟨C,hc,e,he⟩ := hq
    refine ⟨B+C,by positivity,d+e,fun {T} ht v hv => ?_⟩
    rw [map_add,Int.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((hd ht v hv).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hb.le))
      ((he ht v hv).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hc.le)))
  | mul_X p i hp =>
    obtain ⟨B,hb,d,hd⟩ := hp
    refine ⟨B*A+1,by positivity,d+n,fun {T} ht v hv => ?_⟩
    rw [map_mul,MvPolynomial.eval_X,Int.cast_mul,abs_mul]
    have ht0 := zero_le_one.trans ht
    refine (mul_le_mul (hd ht v hv) (hv i) (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

noncomputable def exceptionalGeneric (n : ℕ) : (MvPolynomial (Fin (n+1)) ℤ)[X] :=
  ∑ i : Fin (n+1), C (MvPolynomial.X i) * X^i.val

theorem exceptionalGeneric_eval {n : ℕ} (g : ℤ[X]) (hd : g.natDegree = n) :
    (exceptionalGeneric n).map (MvPolynomial.eval (fun i => g.coeff i.val)) = g := by
  let ψ := MvPolynomial.eval (fun i : Fin (n+1) => g.coeff i.val)
  change Polynomial.mapRingHom ψ (exceptionalGeneric n) = g
  rw [exceptionalGeneric,map_sum]
  change ∑ i : Fin (n+1), (C (MvPolynomial.X i) * X^i.val).map ψ = g
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,ψ,MvPolynomial.eval_X]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (g.coeff i) * X^i)]
  exact (g.as_sum_range_C_mul_X_pow' (n := n+1) (by omega)).symm

noncomputable def exceptionalGenericQ (n : ℕ) :=
  let P := exceptionalCritical n (exceptionalGeneric n)
  resultant P (derivative P) (n-1) (n-1-1)

theorem exceptionalGenericQ_eval {n : ℕ} (hn : 0 < n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) :
    MvPolynomial.eval (fun i => g.coeff i.val) (exceptionalGenericQ n) =
      sieveResultant (exceptionalCritical n g) := by
  unfold exceptionalGenericQ sieveResultant
  dsimp only
  rw [← resultant_map_map,← derivative_map,exceptionalCritical_map,exceptionalGeneric_eval g hd,
    natDegree_derivative,(exceptionalCritical_int hn g hm hd).1]

theorem exceptional_Q_size {n : ℕ} (hn : 0 < n) {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ e : ℕ, ∀ {T : ℝ}, 1 ≤ T → ∀ g : ℤ[X], g.Monic →
      g.natDegree = n → (∀ i ≤ n, |(g.coeff i:ℝ)| ≤ A*T^(n-i)) →
      ((sieveResultant (exceptionalCritical n g)).natAbs:ℝ) ≤ B*T^e := by
  obtain ⟨B,hb,e,he⟩ := exceptional_mv_bound (exceptionalGenericQ n) n ha
  refine ⟨B,hb,e,fun {T} ht g hm hd hc => ?_⟩
  rw [← exceptionalGenericQ_eval hn g hm hd,← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  exact he ht _ fun i => (hc i.val (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.sub_le _ _)) ha)

end Matrices

namespace Matrices
open Real Polynomial

theorem exceptional_log_bound {e n : ℕ} (T H Y : ℝ) (ht : 2 ≤ T) (hh : 1 ≤ H)
    (hy : 0 < Y) (hu : H ≤ T^e) (hv : Y ≤ T^e) :
    ((9 * (3 + 2 * log H) + (1000*(n:ℝ)^2 + 1 + log Y / log 2)) *
       log (√H) + log 2 + log (√H + 2)) / log 2 ≤
      ((9 * (3 + 2 * e) + (1000*(n:ℝ)^2 + 1 + e)) * e + 1 + (2 + e)) *
        (log T / log 2)^2 := by
  have ht0 : 0 < T := by linarith
  have hh0 : 0 < H := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let L := log T / log 2
  have hL : 1 ≤ L := (one_le_div h2).mpr (log_le_log (by norm_num) ht)
  have hL0 := zero_le_one.trans hL
  have hv' : log Y / log 2 ≤ e*L := by
    unfold L
    rw [← mul_div_assoc, ← log_pow]
    exact div_le_div_of_nonneg_right (log_le_log hy hv) h2.le
  have hh' : log H / log 2 ≤ e*L := by
    unfold L
    rw [← mul_div_assoc, ← log_pow]
    exact div_le_div_of_nonneg_right (log_le_log hh0 hu) h2.le
  have hh'' : log H ≤ e*L :=
    (le_div_self (log_nonneg hh) h2 h2').trans hh'
  have hs : √H ≤ H := (sqrt_le_iff.mpr ⟨hh0.le,by nlinarith⟩)
  have hs' : log (√H) / log 2 ≤ e*L :=
    (div_le_div_of_nonneg_right (log_le_log (by positivity) hs) h2.le).trans hh'
  have hu' : log (√H+2) / log 2 ≤ 2+e*L := by
    have hu'' := log_le_log (by positivity : 0 < √H+2) (show √H+2 ≤ 2^2*H by linarith)
    rw [log_mul (by norm_num) hh0.ne',log_pow] at hu''
    push_cast at hu''
    apply (div_le_iff₀ h2).mpr
    linarith [(div_le_iff₀ h2).mp hh']
  rw [add_div,add_div,div_self h2.ne',mul_div_assoc]
  have hs0 : 0 ≤ log (√H) / log 2 :=
    div_nonneg (log_nonneg (one_le_sqrt.mpr hh)) h2.le
  refine le_trans (b := ((9 * (3 + 2 * e) + (1000*(n:ℝ)^2 + 1 + e)) * L) *
    (e*L) + 1 + (2+e*L)) ?_ ?_
  · exact add_le_add (add_le_add_left
      (mul_le_mul (by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hL)])
        hs' hs0 (by positivity)) _) hu'
  change _ ≤ _ * L^2
  nlinarith [mul_nonneg (show 0 ≤ (e:ℝ) by positivity) (show 0 ≤ L^2-L by nlinarith)]

end Matrices

namespace Matrices
open Real Polynomial

noncomputable def exceptionalLogConstant (n e : ℕ) : ℝ :=
  ((9 * (3 + 2 * (e:ℝ)) + (1000*(n:ℝ)^2 + 1 + e)) * e + 1 + (2 + e))

lemma exceptionalLogConstant_pos (n e : ℕ) : 0 < exceptionalLogConstant n e := by
  unfold exceptionalLogConstant
  positivity

theorem exceptional_cost_bound {P : ℤ[X]} (hq : sieveResultant P ≠ 0)
    {D c e : ℕ} (hD : 0 < D) (hc : 0 < c) {T R : ℝ} (ht : 2 ≤ T)
    (hH : (exceptionalLength R c:ℝ) ≤ T^e)
    (hv : ((D*c*P.leadingCoeff.natAbs*(sieveResultant P).natAbs:ℕ):ℝ) ≤ T^e)
    (hp : P ≠ 0) :
    exceptionalSieveCost P D c R ≤ √(exceptionalLength R c) *
      (exceptionalLogConstant P.natDegree e * (log T/log 2)^2) := by
  have hh : (1:ℝ) ≤ exceptionalLength R c := by
    exact_mod_cast (show 1 ≤ exceptionalLength R c by unfold exceptionalLength;omega)
  have hy : 0 < ((D*c*P.leadingCoeff.natAbs*(sieveResultant P).natAbs:ℕ):ℝ) := by
    have := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
    have := Int.natAbs_pos.mpr hq
    positivity
  unfold exceptionalSieveCost
  dsimp only
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exceptional_log_bound (n := P.natDegree)
    T _ _ ht hh hy hH hv) (sqrt_nonneg _)

end Matrices

namespace Matrices
open Polynomial Finset Real

theorem exceptional_scale {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (ha : 0 ≤ A) :
    ∃ e : ℕ, ∀ {T : ℝ}, 2 ≤ T → ∀ g : ℤ[X], g.Monic → g.natDegree = n →
      (∀ i ≤ n, |(g.coeff i:ℝ)| ≤ A*T^(n-i)) →
      ∀ a D, ExceptionalProfile n g a D →
      sieveResultant (exceptionalCritical n g) ≠ 0 →
      let P := exceptionalCritical n g
      let c := exceptionalRadical n D
      let Q := (sieveResultant P).natAbs
      (exceptionalBudget n Q:ℝ) ≤ T^e ∧ (exceptionalBudget n c:ℝ) ≤ T^e ∧
      (exceptionalLength (A*T^n) c:ℝ) ≤ T^e ∧
      ((D*c*P.leadingCoeff.natAbs*Q:ℕ):ℝ) ≤ T^e := by
  obtain ⟨B,hb,d,hd⟩ := exceptional_Q_size (n := n) (by omega) ha
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (B + (exceptionalWildBound n).factorial + (2*A+2) + (n:ℝ)^n)
      (by norm_num : (1:ℝ) < 2)
  let u := k+d
  let v := k+u*n
  let e := v+u+k+u+n
  refine ⟨e,?_⟩
  intro T ht g hm hg hG a D hP hq
  let P := exceptionalCritical n g
  let Q := (sieveResultant P).natAbs
  let c := exceptionalRadical n D
  have ht1 : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hK := hk.le.trans (pow_le_pow_left₀ (by norm_num) ht k)
  have hn0 := pow_nonneg (Nat.cast_nonneg (α := ℝ) n) n
  have hw := Nat.cast_nonneg (α := ℝ) (exceptionalWildBound n).factorial
  have hQ : (Q:ℝ) ≤ T^u := by
    refine le_trans (hd ht1 g hm hg hG) ?_
    rw [show u = k+d from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hbq : (exceptionalBudget n Q:ℝ) ≤ T^v := by
    unfold exceptionalBudget
    push_cast
    rw [show v = k+u*n from rfl, pow_add,pow_mul]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hQ n) (by positivity) (by positivity)
  have hc : c ∣ Q := Int.natCast_dvd.mp hP.obstruction
  have hq0 : 0 < Q := Int.natAbs_pos.mpr hq
  have hc' : (c:ℝ) ≤ T^u := le_trans (by exact_mod_cast Nat.le_of_dvd hq0 hc) hQ
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc hq0
  have hD : (D:ℝ) ≤ T^v := le_trans (by exact_mod_cast Nat.le_of_dvd (show 0 < exceptionalBudget n Q by unfold exceptionalBudget; positivity) (hP.dvd_budget hc)) hbq
  have hbudget := hbq.trans (pow_le_pow_right₀ ht1 (by unfold e;omega : v ≤ e))
  refine ⟨hbudget,?_,?_,?_⟩
  · apply le_trans _ hbudget
    exact_mod_cast Nat.le_of_dvd (show 0 < exceptionalBudget n Q by unfold exceptionalBudget;positivity)
      (show exceptionalBudget n c ∣ exceptionalBudget n Q from
        mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hc n))
  · have hh := exceptional_length_bound (one_le_pow₀ (n := n) ht1) ha hc0
    refine le_trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (le_min (one_le_pow₀ ht1) (by exact_mod_cast hc0))) hh) ?_
    refine le_trans (b := T^(k+n)) ?_ (pow_le_pow_right₀ ht1 (by unfold e;omega))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · change ((D*c*P.leadingCoeff.natAbs*Q:ℕ):ℝ) ≤ T^e
    have hl : (P.leadingCoeff.natAbs:ℝ) ≤ T^k := by
      rw [(exceptionalCritical_int (by omega) g hm hg).2,Int.natAbs_pow,Int.natAbs_natCast,Nat.cast_pow]
      linarith
    push_cast
    refine le_trans (b := T^(v+u+k+u)) ?_ (pow_le_pow_right₀ ht1 (by unfold e;omega))
    rw [pow_add,pow_add,pow_add]
    gcongr

end Matrices

namespace Matrices
open Real Finset

/-- Absorb the choice of a divisor, local multiplicities and both logarithms
of the square-value sieve. -/
theorem exceptional_subpower (b e : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ {M : ℕ}, 0 < M → (M:ℝ) ≤ T^e →
      ∀ {D : ℕ}, D ∣ M →
        (M.divisors.card:ℝ) * ((D.divisors.card:ℝ)^b * (log T/log 2)^2) ≤ C*T^ε := by
  obtain ⟨C,hc,h⟩ := Prescribed.subpower (b+2) (e+1) he
  refine ⟨C/(log 2)^2,by have := log_pos (by norm_num : (1:ℝ) < 2);positivity,?_⟩
  intro T ht M hm hu D hd
  have ht1 : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hh : (M:ℝ) ≤ ((2*((e+1:ℕ):ℝ)+1)*T)^(2*(e+1)*(e+1)) := by
    refine hu.trans ((pow_le_pow_right₀ ht1 (by nlinarith : e ≤ 2*(e+1)*(e+1))).trans ?_)
    exact pow_le_pow_left₀ ht0.le (le_mul_of_one_le_left ht0.le (by linarith [Nat.cast_nonneg (α := ℝ) (e+1)])) _
  have hv := h ht (by omega : 1 ≤ e+1) (fun _ => M) (fun _ => hm) (fun _ => hh)
  rw [Fin.prod_univ_one] at hv
  have hcard : (1:ℝ) ≤ M.divisors.card := by
    exact_mod_cast (show 1 ≤ M.divisors.card from
      card_pos.mpr ⟨M,Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩⟩)
  have hc' : (D.divisors.card:ℝ) ≤ M.divisors.card := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hm.ne' hd)
  have hl : 1 ≤ log (2*T) := by
    rw [log_mul (by norm_num) ht0.ne']
    have hv := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hv
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) ht]
  have hlog := log_nonneg ht1
  have hlog' := log_le_log ht0 (show T ≤ 2*T by linarith)
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ hv) (sq_nonneg _)
  rw [← mul_assoc, mul_comm _ (log T ^ 2)]
  have he1 : (M.divisors.card:ℝ) * (D.divisors.card:ℝ)^b ≤ (M.divisors.card:ℝ)^(b+2) := by
    refine le_trans ?_ (pow_le_pow_right₀ hcard (by omega : b+1 ≤ b+2))
    rw [pow_succ',mul_le_mul_iff_right₀ (by linarith : 0 < (M.divisors.card:ℝ))]
    exact pow_le_pow_left₀ (by positivity) hc' _
  exact mul_le_mul ((pow_le_pow_left₀ hlog hlog' 2).trans (pow_le_pow_right₀ hl (by omega)))
    he1 (by positivity) (by positivity)

end Matrices

namespace Matrices
open Real Polynomial Finset

theorem exceptional_vertical_cost {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (hm : g.Monic) (hd : g.natDegree = n) (h : ExceptionalProfile n g a D)
    (hq : sieveResultant (exceptionalCritical n g) ≠ 0)
    {T R : ℝ} (ht : 2 ≤ T) {e : ℕ}
    (hh : (exceptionalLength R (exceptionalRadical n D):ℝ) ≤ T^e)
    (hy : ((D * exceptionalRadical n D * (exceptionalCritical n g).leadingCoeff.natAbs *
      (sieveResultant (exceptionalCritical n g)).natAbs:ℕ):ℝ) ≤ T^e) :
    verticalCost n D g R ≤ 2 * exceptionalLogConstant (n-1) e *
      ((D.divisors.card:ℝ)^(n-1) * (log T/log 2)^2) *
      √(exceptionalLength R (exceptionalRadical n D)) := by
  let c := exceptionalRadical n D
  have hc : 0 < c := prod_pos fun p hv => ((mem_exceptionalPrimes h.positive.ne').mp hv).1.pos
  have hd' := (exceptionalCritical_int (by omega) g hm hd).1
  have hp : exceptionalCritical n g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (p := exceptionalCritical n g) (by rw [hd'];omega)
  have hs := exceptional_cost_bound hq h.positive hc ht hh hy hp
  rw [hd'] at hs
  have hl := exceptional_loss h.positive
    (show exceptionalPrimes n D ⊆ D.primeFactors from filter_subset _ _) (n-1)
  unfold verticalCost
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num))
    (by positivity)) ?_
  have hL := exceptionalLogConstant_pos (n-1) e
  have hv : ((n-1:ℕ):ℝ)^(exceptionalPrimes n D).card ≤ (D.divisors.card:ℝ)^(n-1) :=
    by exact_mod_cast hl
  refine le_trans (mul_le_mul_of_nonneg_right hv (by positivity)) ?_
  exact le_of_eq (by ring)

end Matrices

namespace Matrices
open Real Polynomial Finset

structure ExceptionalBox (n : ℕ) (A T : ℝ) (D : ℕ) (P : ℤ[X]) : Prop where
  primitive : ExceptionalPrimitive n D (verticalBase P) (P.coeff 0)
  coeff : ∀ i ≤ n, |(P.coeff i:ℝ)| ≤ A*T^(n-i)
  regular : sieveResultant (exceptionalCritical n (verticalBase P)) ≠ 0

def exceptionalLossPower (n : ℕ) := exceptionalCompletionBound n * (n-2) + (n-1)

noncomputable def exceptionalLoss (n D : ℕ) (T : ℝ) :=
  (D.divisors.card:ℝ)^(exceptionalLossPower n) * (log T/log 2)^2

noncomputable def exceptionalPrefixConstant (n : ℕ) (A : ℝ) :=
  √(exceptionalWildBound n) * (2*A+2)^(n-2)

structure ExceptionalScale (n e : ℕ) (A T : ℝ) (D : ℕ) (P : ℤ[X]) : Prop where
  qbudget : (exceptionalBudget n
    (sieveResultant (exceptionalCritical n (verticalBase P))).natAbs:ℝ) ≤ T^e
  cbudget : (exceptionalBudget n (exceptionalRadical n D):ℝ) ≤ T^e
  vertical : verticalCost n D (verticalBase P) (A*T^n) ≤ 2 * exceptionalLogConstant (n-1) e *
    ((D.divisors.card:ℝ)^(n-1) * (log T/log 2)^2) *
    √(exceptionalLength (A*T^n) (exceptionalRadical n D))

theorem exceptional_uniform {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (ha : 0 ≤ A) :
    ∃ e : ℕ, ∀ {T : ℝ}, 2 ≤ T → ∀ {D P}, ExceptionalBox n A T D P →
      ExceptionalScale n e A T D P := by
  obtain ⟨e,he⟩ := exceptional_scale hn ha
  refine ⟨e,?_⟩
  intro T ht D P h
  have hh := h.primitive.profile hn
  have hb (i : ℕ) (hi : i ≤ n) : |((verticalBase P).coeff i:ℝ)| ≤ A*T^(n-i) := by
    by_cases hz : i = 0
    · have ht0 : 0 < T := by linarith
      rw [hz,h.primitive.2.2.1, Int.cast_zero,abs_zero]
      positivity
    simpa only [verticalBase,coeff_sub,coeff_C,ite_eq_right hz,sub_zero] using h.coeff i hi
  obtain ⟨hu,hv,hw,hy⟩ :=
    he ht _ h.primitive.1 h.primitive.2.1 hb _ _ hh h.regular
  exact ⟨hu,hv, exceptional_vertical_cost hn h.primitive.1 h.primitive.2.1 hh h.regular ht hw hy⟩

theorem exceptional_small_normalized {n e D : ℕ} (hn : 2 ≤ n) {A T : ℝ}
    (ha : 0 ≤ A) (ht : 2 ≤ T) (S : Finset ℤ[X]) (hs : S.Nonempty)
    (h : ∀ P ∈ S, ExceptionalBox n A T D P)
    (hu : ∀ P ∈ S, ExceptionalScale n e A T D P)
    (hc : (exceptionalRadical n D:ℝ) ≤ T^(n-1)) :
    (S.card:ℝ) * √D ≤ exceptionalPrefixConstant n A *
      (2 * exceptionalLogConstant (n-1) e) * exceptionalLoss n D T *
        T^(n*(n-1)/2-1) * √(exceptionalLength (A*T^n) (exceptionalRadical n D)) := by
  have ht1 : 1 ≤ T := by linarith
  obtain ⟨P,hP,hv⟩ := exceptional_fixed hn (fun i => A*T^i) S hs
    (fun p hp => (h p hp).primitive)
    (fun p hp j hj => by
      have hh := (h p hp).coeff (n-j) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self (mem_Icc.mp hj).2] at hh)
    (fun p hp => (h p hp).regular)
  have hr := exceptional_prefix_budget hn ((h P hP).primitive.profile hn) ht1 ha hc
  have hx := (hu P hP).vertical
  have hL := exceptionalLogConstant_pos (n-1) e
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hx
    (prod_nonneg fun i _ => by unfold exceptionalPrefixCost; positivity))
  refine le_trans (mul_le_mul_of_nonneg_right hv' (sqrt_nonneg _)) ?_
  rw [mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right hr (by positivity)) ?_
  unfold exceptionalPrefixConstant exceptionalLoss exceptionalLossPower
  rw [mul_pow,← pow_mul,pow_add]
  exact le_of_eq (by ring)

end Matrices

namespace Matrices
open Finset Polynomial Real

theorem exceptional_budget_sum {n e : ℕ} {ε C : ℝ} (hC : 0 < C)
    (hu : ∀ {T : ℝ}, 2 ≤ T → ∀ {M : ℕ}, 0 < M → (M:ℝ) ≤ T^e →
      ∀ {D : ℕ}, D ∣ M → (M.divisors.card:ℝ) * exceptionalLoss n D T ≤ C*T^ε)
    {T : ℝ} (ht : 2 ≤ T) {M : ℕ} (hm : 0 < M) (he : (M:ℝ) ≤ T^e)
    (S : Finset ℤ[X]) (v : ℤ[X] → ℕ) (h : ∀ P ∈ S, v P ∣ M)
    {B : ℝ} (hb : 0 ≤ B)
    (hD : ∀ A ⊆ S, A.Nonempty → ∀ D, (∀ P ∈ A, v P = D) →
      (A.card:ℝ) ≤ B * exceptionalLoss n D T) :
    (S.card:ℝ) ≤ B * (C*T^ε) := by
  classical
  have ht0 : 0 < T := by linarith
  have hs : S.image v ⊆ M.divisors := by
    intro D hd
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨h P hP,hm.ne'⟩
  have hh : 0 < (M.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨M,Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩⟩
  refine (exceptional_fibres S v (L := B*(C*T^ε)/M.divisors.card) ?_).trans ?_
  · intro D hd
    obtain ⟨P,hP,heq⟩ := mem_image.mp hd
    refine le_trans (hD _ (filter_subset _ _) ⟨P,mem_filter.mpr ⟨hP,heq⟩⟩ D
      (fun p hp => (mem_filter.mp hp).2)) ?_
    rw [le_div_iff₀ hh,mul_assoc,mul_comm (exceptionalLoss _ _ _)]
    exact mul_le_mul_of_nonneg_left (hu ht hm he (heq ▸ h P hP)) hb
  · have hh' : ((S.image v).card:ℝ) ≤ M.divisors.card := by exact_mod_cast card_le_card hs
    refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans_eq ?_
    rw [mul_div_cancel₀ _ hh.ne']

lemma exceptional_small_length {T A : ℝ} {n c : ℕ} (_hn : 2 ≤ n) (ha : 0 ≤ A)
    (ht : 1 ≤ T) (hc : 0 < c) (hu : (c:ℝ) ≤ T^(n-1)) :
    √(exceptionalLength (A*T^n) c) * √c ≤ √(2*A+2) * √(T^n) := by
  rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
  have he := exceptional_length_bound (one_le_pow₀ (n := n) ht) ha hc
  rw [min_eq_right (hu.trans (pow_le_pow_right₀ ht (by omega)))] at he
  exact sqrt_le_sqrt he

lemma exceptional_large_length {T A : ℝ} {n c : ℕ} (hn : 2 ≤ n) (ha : 0 ≤ A)
    (ht : 1 ≤ T) (hc : 0 < c) (hu : T^(n-1) ≤ (c:ℝ)) :
    √(exceptionalLength (A*T^n) c) ≤ √(2*A+2) * √T := by
  have ht0 := zero_lt_one.trans_le ht
  rw [← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  apply le_of_mul_le_mul_right _ (pow_pos ht0 (n-1))
  have he := exceptional_length_bound (one_le_pow₀ (n := n) ht) ha hc
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_min (pow_le_pow_right₀ ht (by omega : n-1 ≤ n)) hu) (Nat.cast_nonneg _)) ?_
  rw [mul_assoc, ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact he

end Matrices
