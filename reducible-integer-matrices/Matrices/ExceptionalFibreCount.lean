module

public import Matrices.SieveHalfSquareCount
public import Matrices.SieveHalfRadical
public import Matrices.ExceptionalProfile
public import Matrices.ExceptionalLocal

@[expose] public section

namespace Matrices
open Finset Polynomial Real

noncomputable def exceptionalLength (R : ℝ) (c : ℕ) : ℕ :=
  ⌊(2*R)/c⌋₊ + 2

theorem exceptional_progression {c : ℕ} (hc : 0 < c) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod c) = (b : ZMod c)) :
    ∃ (a : ℤ) (U : Finset ℕ), S.card = U.card ∧
      U ⊆ range (exceptionalLength R c) ∧ ∀ k ∈ U, a + c*k ∈ S := by
  classical
  rcases S.eq_empty_or_nonempty with hS|hS
  · exact ⟨0,∅,by simp [hS]⟩
  let a := S.min' hS
  have ha : a ∈ S := min'_mem S hS
  have hdiv (b : ↥S) : ∃ k : ℕ, b.val = a + c*k := by
    obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h a ha b b.property)
    have hz' : 0 ≤ z := nonneg_of_mul_nonneg_right
      (hz ▸ sub_nonneg.mpr (min'_le S b b.property)) (by exact_mod_cast hc : 0 < (c:ℤ))
    exact ⟨z.toNat,by rw [Int.toNat_of_nonneg hz', ← hz, add_sub_cancel]⟩
  choose v hv using hdiv
  have hi : Function.Injective v := by
    intro b d he
    apply Subtype.ext
    rw [hv b,hv d,he]
  refine ⟨a,univ.image v,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe],?_,?_⟩
  · intro j hj
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    have hh : (v b:ℝ) ≤ (2*R)/c := by
      rw [le_div_iff₀ (by positivity)]
      have he := congrArg (Int.cast (R := ℝ)) (hv b)
      push_cast at he
      nlinarith [(abs_le.mp (hR b b.property)).2,(abs_le.mp (hR a ha)).1]
    have hle := Nat.le_floor hh
    rw [mem_range, exceptionalLength]
    omega
  · intro j hj
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    rw [← hv]
    exact b.property

theorem exceptional_progression_count {c : ℕ} (hc : 0 < c) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod c) = (b : ZMod c)) :
    S.card ≤ exceptionalLength R c := by
  obtain ⟨_,U,he,hu,_⟩ := exceptional_progression hc S hR h
  exact he.trans_le ((card_le_card hu).trans_eq (card_range _))

end Matrices

namespace Matrices
open Finset Polynomial
noncomputable section

def exceptionalModulus (m : ℕ) (s : Finset ℕ) (e : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∏ k ∈ s, if m+2 ≤ j+e k then (k:ℝ) else 1

theorem exceptional_savings {m : ℕ} (hm : 0 < m) {T : ℝ} (ht : 1 ≤ T)
    (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ p ∈ s, e p ∈ Icc 2 m)
    (hq : ∀ p ∈ s, 1 ≤ (p:ℝ)) (hc : ∏ p ∈ s,(p:ℝ) ≤ T^m) :
    (∏ k ∈ s, (k:ℝ)^e k) ≤ (∏ j ∈ Icc 2 m, min (T^j) (exceptionalModulus m s e j))^2 := by
  have ht0 := zero_le_one.trans ht
  have hn j : 1 ≤ exceptionalModulus m s e j := by
    apply one_le_prod₀
    intro k hk
    split
    · exact hq _ hk
    · exact le_rfl
  have hm' j : exceptionalModulus m s e j ≤ T^m := by
    refine le_trans (b := ∏ k ∈ s,(k:ℝ)) ?_ hc
    apply prod_le_prod₀
    · intro k hk
      split
      · exact zero_le_one.trans (hq k hk)
      · exact zero_le_one
    · intro k hk
      split
      · exact le_rfl
      · exact hq _ hk
  have hstep j (hj : j ∈ Icc 2 m) : exceptionalModulus m s e j ^ j ≤
      min (T^j) (exceptionalModulus m s e j)^m := by
    rcases le_total (T^j) (exceptionalModulus m s e j) with h|h
    · rw [min_eq_left h,← pow_mul,Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (zero_le_one.trans (hn j)) (hm' j) _
    · rw [min_eq_right h]
      exact pow_le_pow_right₀ (hn _) (mem_Icc.mp hj).2
  apply le_of_pow_le_pow_left₀ hm.ne' (sq_nonneg _)
  rw [← pow_mul,Nat.mul_comm 2 m,pow_mul,← prod_pow,← prod_pow]
  refine le_trans (b := (∏ j ∈ Icc 2 m, exceptionalModulus m s e j ^ j)^2) ?_
    (pow_le_pow_left₀ (prod_nonneg fun j _ => pow_nonneg (zero_le_one.trans (hn j)) _)
      (prod_le_prod₀ (fun j _ => pow_nonneg (zero_le_one.trans (hn j)) _) hstep) _)
  simp only [exceptionalModulus,← prod_pow,← pow_mul]
  rw [prod_comm (s := Icc 2 m) (t := s)]
  apply prod_le_prod₀ (fun k hk => pow_nonneg (zero_le_one.trans (hq k hk)) _)
  intro k hk
  refine (pow_le_pow_right₀ (hq k hk) (ramification_weight (he k hk))).trans_eq ?_
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j hj
  by_cases hj' : m+2 ≤ j+e k
  · rw [ite_eq_left hj',ite_eq_left hj',Nat.mul_comm]
  · rw [ite_eq_right hj',ite_eq_right hj',pow_zero,one_pow]

def exceptionalPrefixPrimes (n D j : ℕ) :=
  (exceptionalPrimes n D).filter (fun p => n+1 ≤ j + D.factorization p)

def exceptionalPrefixRadical (n D j : ℕ) :=
  ∏ p ∈ exceptionalPrefixPrimes n D j,p

theorem exceptional_profile_savings {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (h : ExceptionalProfile n g a D) {T : ℝ} (ht : 1 ≤ T)
    (hc : (exceptionalRadical n D:ℝ) ≤ T^(n-1)) :
    (D:ℝ) ≤ (exceptionalWildBound n:ℝ) *
      (∏ j ∈ Icc 2 (n-1), min (T^j) (exceptionalPrefixRadical n D j:ℝ))^2 := by
  obtain ⟨b,hb,hb'⟩ := h.wild
  have hh (p : ℕ) (hp : p ∈ exceptionalPrimes n D) : 1 ≤ (p:ℝ) :=
    by exact_mod_cast ((mem_exceptionalPrimes h.positive.ne').mp hp).1.pos
  have hrad : (∏ p ∈ exceptionalPrimes n D, (p:ℝ)) ≤ T^(n-1) := by
    simpa only [exceptionalRadical,Nat.cast_prod] using hc
  have he (j : ℕ) : exceptionalModulus (n-1) (exceptionalPrimes n D) D.factorization j =
      (exceptionalPrefixRadical n D j:ℝ) := by
    unfold exceptionalPrefixRadical exceptionalPrefixPrimes exceptionalModulus
    rw [Nat.cast_prod,prod_filter,show n-1+2=n+1 by omega]
  have hs := exceptional_savings (by omega : 0 < n-1) ht _ _ h.tame hh hrad
  simp only [he] at hs
  have hv := congrArg (Nat.cast (R := ℝ)) hb'
  simp only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow] at hv
  rw [hv]
  exact mul_le_mul (by exact_mod_cast (mem_Icc.mp hb).2) hs
    (prod_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)

end
end Matrices

namespace Matrices
open Finset NumberField Polynomial

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_crt {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {A : Type*} (S : Finset A) (u : A → ℤ) (L : ℕ)
    (h : ∀ p ∈ s, (S.image (fun a => (u a : ZMod p))).card ≤ L) :
    (S.image (fun a => (u a : ZMod (∏ p ∈ s, p)))).card ≤ L^s.card := by
  classical
  let c := ∏ p ∈ s, p
  let V := S.image (fun a => (u a : ZMod c))
  let U (p : ↥s) := S.image (fun a => (u a : ZMod p.val))
  choose v hv he using fun x : ↥V => mem_image.mp x.property
  let w (x : ↥V) (p : ↥s) : ↥(U p) := ⟨(u (v x) : ZMod p.val),mem_image_of_mem _ (hv x)⟩
  have hw : Function.Injective w := by
    intro x y heq
    apply Subtype.ext
    rw [← he, ← he]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    apply exceptional_prime_product_dvd hs
    intro p hp
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      (congrArg Subtype.val (congrFun heq ⟨p,hp⟩))
  have hh := Fintype.card_le_of_injective w hw
  rw [Fintype.card_pi, Fintype.card_coe] at hh
  refine hh.trans (le_trans (b := ∏ _p : ↥s, L) ?_ (by simp))
  refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p _ => ?_
  rw [Fintype.card_coe]
  exact h p p.property

theorem exceptional_root_residues {n : ℕ} (hn : 0 < n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) (D : ℕ) (S : Finset ℤ)
    (h : ∀ a ∈ S, ExceptionalProfile n g a D) :
    (S.image (fun a : ℤ => (a : ZMod (exceptionalRadical n D)))).card ≤
      (n-1)^(exceptionalPrimes n D).card := by
  classical
  have hp p (h : p ∈ exceptionalPrimes n D) :=
    (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1
  apply exceptional_crt hp S id
  intro p hmem
  let : Fact p.Prime := ⟨hp p hmem⟩
  let ψ := Int.castRingHom (ZMod p)
  let P := exceptionalCritical n g
  have hP : P.map ψ ≠ 0 := by
    have hl : (n : ZMod p) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt hn (mem_filter.mp hmem).2
    intro he
    have hc := congrArg (fun Q => coeff Q P.natDegree) he
    change (P.map ψ).coeff P.natDegree = (0 : (ZMod p)[X]).coeff P.natDegree at hc
    rw [coeff_map, ← leadingCoeff, coeff_zero, (exceptionalCritical_int hn g hm hd).2,
      map_pow, map_natCast] at hc
    exact pow_ne_zero _ hl hc
  refine (card_le_card (t := (P.map ψ).roots.toFinset) ?_).trans
    ((Multiset.toFinset_card_le _).trans ((P.map ψ).card_roots'.trans
      (natDegree_map_le.trans_eq (exceptionalCritical_int hn g hm hd).1)))
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [Multiset.mem_toFinset,mem_roots hP,IsRoot]
  change eval (ψ a) (P.map ψ) = 0
  rw [eval_map_apply]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact dvd_trans (Int.natCast_dvd_natCast.mpr
    (dvd_prod_of_mem (fun p => p) hmem)) (h a ha).root

end Matrices

namespace Matrices
open NumberField Finset Polynomial
attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_fibres {α β : Type*} [DecidableEq β] (S : Finset α)
    (u : α → β) {L : ℝ} (h : ∀ b ∈ S.image u,
      ((S.filter (fun a => u a = b)).card:ℝ) ≤ L) :
    (S.card:ℝ) ≤ (S.image u).card * L := by
  classical
  have he := sum_fiberwise_of_maps_to (s := S) (t := S.image u)
    (g := u) (fun _ ha => mem_image_of_mem u ha) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  exact (sum_le_sum h).trans_eq (by simp)

theorem exceptional_choices {c : ℕ} (hc : 0 < c) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R) :
    (S.card:ℝ) ≤ (S.image (fun a : ℤ => (a:ZMod c))).card * (exceptionalLength R c:ℝ) := by
  refine exceptional_fibres S (fun a : ℤ => (a:ZMod c)) fun b _ => ?_
  apply Nat.cast_le.mpr
  exact exceptional_progression_count hc (R := R) (S.filter fun a => (a:ZMod c) = b) (fun a ha => hR a (mem_filter.mp ha).1)
    (fun a ha u hu => (mem_filter.mp ha).2.trans (mem_filter.mp hu).2.symm)

def ExceptionalDisc (n D : ℕ) (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧
    ∃ f : ℚ[X], ∃ _h : Fact (Irreducible f), P.map (algebraMap ℤ ℚ) = f ∧
      (discr (AdjoinRoot f)).natAbs = D

theorem exceptional_prefix_choices {n D j : ℕ} (hj : 0 < j)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalDisc n D P)
    (hc : ∀ P ∈ S, ∀ Q ∈ S, ∀ i < j, P.coeff (n-i) = Q.coeff (n-i))
    {R : ℝ} (hR : ∀ P ∈ S, |(P.coeff (n-j):ℝ)| ≤ R) :
    ((S.image fun P => P.coeff (n-j)).card:ℝ) ≤
      ((exceptionalCompletionBound n:ℝ) ^ (exceptionalPrefixPrimes n D j).card) *
      (exceptionalLength R (exceptionalPrefixRadical n D j):ℝ) := by
  classical
  let s := exceptionalPrefixPrimes n D j
  have hp p (h : p ∈ s) :=
    (Nat.mem_primeFactors.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hpos : 0 < exceptionalPrefixRadical n D j := prod_pos fun p hv => (hp p hv).pos
  refine (exceptional_choices hpos _ ?_).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  · intro a ha
    obtain ⟨P,hP,rfl⟩ := mem_image.mp ha
    exact hR _ hP
  rw [image_image]
  have hw p (h : p ∈ s) := (mem_filter.mp (mem_filter.mp h).1).2
  have hh := exceptional_crt hp S (fun P => P.coeff (n-j)) (exceptionalCompletionBound n)
  rw [← Nat.cast_pow, Nat.cast_le]
  refine hh fun p hv => ?_
  let : Fact p.Prime := ⟨hp p hv⟩
  apply exceptional_local (k := D.factorization p) (hw p hv)
  · intro P hP
    obtain ⟨hm,hd,f,hf,he,hu⟩ := h P hP
    exact ⟨hm,hd,f,hf,he,by rw [hu]⟩
  · intro P hP Q hQ i hi
    have := (mem_filter.mp hv).2
    exact hc P hP Q hQ i (by omega)

end Matrices

namespace Matrices
open Finset Polynomial

/-- Count a triangular system of restrictions one coefficient at a time.
The terminal fibre is reserved for the square-value sieve. -/
theorem exceptional_prefix_count {n : ℕ} (S : Finset ℤ[X]) (B : ℕ → ℝ)
    (hB : ∀ i, 0 ≤ B i) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, 2 ≤ i → i < n → ∀ A ⊆ S,
      (∀ P ∈ A, ∀ Q ∈ A, ∀ k < i, P.coeff (n-k) = Q.coeff (n-k)) →
      ((A.image (fun P => P.coeff (n-i))).card:ℝ) ≤ B i)
    (he : ∀ A ⊆ S, (∀ P ∈ A, ∀ Q ∈ A, ∀ k < n,
      P.coeff (n-k) = Q.coeff (n-k)) → (A.card:ℝ) ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ n)
    (A : Finset ℤ[X]) (ha : A ⊆ S)
    (hc : ∀ P ∈ A, ∀ Q ∈ A, ∀ k < j, P.coeff (n-k) = Q.coeff (n-k)) :
    (A.card:ℝ) ≤ (∏ i ∈ Icc j (n-1), B i)*L := by
  classical
  by_cases hh : j = n
  · subst j
    rw [Icc_eq_empty_of_lt (by omega : n-1 < n), prod_empty, one_mul]
    exact he A ha hc
  have hjn : j < n := by omega
  have hI : Icc j (n-1) = insert j (Icc (j+1) (n-1)) := by
    ext x; simp only [mem_Icc,mem_insert]; omega
  rw [hI, prod_insert (by simp),mul_assoc]
  refine (exceptional_fibres A (fun P => P.coeff (n-j)) ?_).trans
    (mul_le_mul_of_nonneg_right (h j hj hjn A ha hc)
      (mul_nonneg (prod_nonneg fun i _ => hB i) hL))
  intro b _
  refine exceptional_prefix_count S B hB hL h he (j+1) (by omega) hjn _ 
    (Subset.trans (filter_subset _ _) ha) ?_
  intro P hP Q hQ k hk
  by_cases hkj : k = j
  · rw [hkj]
    exact (mem_filter.mp hP).2.trans (mem_filter.mp hQ).2.symm
  exact hc P (mem_filter.mp hP).1 Q (mem_filter.mp hQ).1 k (by omega)
termination_by n-j

end Matrices

namespace Matrices
open Finset Polynomial Real

noncomputable def exceptionalSieveCost (P : ℤ[X]) (D c : ℕ) (R : ℝ) : ℝ :=
  let H := exceptionalLength R c
  √H * ((9 * (3 + 2 * log H) + (1000*(P.natDegree:ℝ)^2 + 1 +
    log (D * c * P.leadingCoeff.natAbs * (sieveResultant P).natAbs:ℕ) / log 2)) *
    log (√H) + log 2 + log (√H + 2)) / log 2

theorem exceptional_one_progression {P : ℤ[X]} (hp : 0 < P.natDegree)
    (hq : sieveResultant P ≠ 0) {d : ℤ} (hd : d ≠ 0)
    {c : ℕ} (hc : 0 < c) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod c) = (b : ZMod c))
    (hs : ∀ a ∈ S, ∃ z : ℤ, d * P.eval a = z^2) :
    (S.card:ℝ) ≤ exceptionalSieveCost P d.natAbs c R := by
  obtain ⟨a,U,he,hu,hw⟩ := exceptional_progression hc S hR h
  have hn : sieveBadFactor P d c ≠ 0 := by
    have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
    unfold sieveBadFactor
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (by positivity)) hl) hq
  have hh := sieve_square_count_explicit (a := a) hp hn
    (by unfold exceptionalLength; omega) U hu (fun k hk => hs _ (hw k hk))
  rw [he]
  unfold exceptionalSieveCost
  dsimp only
  rw [le_div_iff₀ (log_pos (by norm_num))]
  simpa only [sieveBadFactor,Int.natAbs_mul,Int.natAbs_natCast] using hh

theorem exceptional_constant_count {n D : ℕ} (hn : 2 ≤ n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) (hq : sieveResultant (exceptionalCritical n g) ≠ 0)
    (hD : 0 < D) {R : ℝ} (S : Finset ℤ)
    (hR : ∀ a ∈ S, |(a:ℝ)| ≤ R)
    (hs : ∀ a ∈ S, ExceptionalProfile n g a D) :
    (S.card:ℝ) ≤ (n-1:ℕ)^(exceptionalPrimes n D).card *
      (2 * exceptionalSieveCost (exceptionalCritical n g) D (exceptionalRadical n D) R) := by
  classical
  let c := exceptionalRadical n D
  let P := exceptionalCritical n g
  let L := exceptionalSieveCost P D c R
  let f (z : ℤ) := (z : ZMod c)
  have hc : 0 < c := prod_pos fun p hv => ((mem_exceptionalPrimes hD.ne').mp hv).1.pos
  have hp : 0 < P.natDegree := by rw [(exceptionalCritical_int (by omega) g hm hd).1];omega
  have hL : 0 ≤ L := by
    have hh := exceptional_one_progression hp hq (Int.natCast_ne_zero.mpr hD.ne')
      hc (R := R) ∅ (by simp) (by simp) (by simp)
    simpa [L] using hh
  refine (exceptional_fibres S f (L := 2*L) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · intro b _
    let U := S.filter fun a => f a = b
    let V (d : ℤ) := U.filter fun a => ∃ z : ℤ, d * P.eval a = z^2
    have hv (d : ℤ) (he : d.natAbs = D) : ((V d).card:ℝ) ≤ L := by
      have hh := exceptional_one_progression hp hq
        (show d ≠ 0 by intro h; simp [h] at he;omega) hc (R := R) (V d)
        (fun a ha => hR a (mem_filter.mp (mem_filter.mp ha).1).1)
        (fun a ha u hu => (mem_filter.mp (mem_filter.mp ha).1).2.trans
          (mem_filter.mp (mem_filter.mp hu).1).2.symm)
        (fun a ha => (mem_filter.mp ha).2)
      rwa [he] at hh
    have hu : U ⊆ V D ∪ V (-D) := by
      intro a ha
      obtain ⟨d,hd,hz⟩ := (hs a (mem_filter.mp ha).1).square
      rcases Int.natAbs_eq d with h|h
      · rw [hd] at h
        exact mem_union_left _ (mem_filter.mpr ⟨ha,h ▸ hz⟩)
      · rw [hd] at h
        exact mem_union_right _ (mem_filter.mpr ⟨ha,h ▸ hz⟩)
    rw [two_mul]
    exact (Nat.cast_le.mpr ((card_le_card hu).trans (card_union_le _ _))).trans
      (by rw [Nat.cast_add]; exact add_le_add (hv _ (by simp)) (hv _ (by simp)))
  · exact_mod_cast exceptional_root_residues (by omega) g hm hd D S hs

end Matrices

namespace Matrices
open Finset NumberField Module Polynomial MulAction

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

def ExceptionalPrimitive (n D : ℕ) (g : ℤ[X]) (a : ℤ) : Prop :=
  g.Monic ∧ g.natDegree = n ∧ g.coeff 0 = 0 ∧ g.coeff (n-1) = 0 ∧
  ∃ f : ℚ[X], ∃ _h : Fact (Irreducible f), (g + C a).map (algebraMap ℤ ℚ) = f ∧
    (discr (AdjoinRoot f)).natAbs = D ∧
    IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField) ∧ ¬ FullSymmetric n f

theorem ExceptionalPrimitive.profile {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (h : ExceptionalPrimitive n D g a) : ExceptionalProfile n g a D := by
  obtain ⟨hm,hd,_,_,f,hf,he,rfl,hprim,hbad⟩ := h
  exact exceptional_profile hn g hm hd a f he hprim hbad

theorem ExceptionalPrimitive.disc {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (h : ExceptionalPrimitive n D g a) : ExceptionalDisc n D (g+C a) := by
  obtain ⟨hm,hd,_,_,f,hf,he,hD,_⟩ := h
  have hc : (C a).natDegree < g.natDegree := by rw [natDegree_C, hd];omega
  exact ⟨hm.add_of_left (degree_lt_degree hc),
    (natDegree_add_eq_left_of_natDegree_lt hc).trans hd, f,hf,he,hD⟩

noncomputable def exceptionalPrefixCost (n D : ℕ) (R : ℕ → ℝ) (j : ℕ) : ℝ :=
  (exceptionalCompletionBound n:ℝ) ^ (exceptionalPrefixPrimes n D j).card *
    exceptionalLength (R j) (exceptionalPrefixRadical n D j)

theorem exceptional_fibre_count {n D : ℕ} (hn : 2 ≤ n)
    (R : ℕ → ℝ) (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalDisc n D P)
    (hR : ∀ P ∈ S, ∀ j ∈ Icc 2 (n-1), |(P.coeff (n-j):ℝ)| ≤ R j)
    (ht : ∀ P ∈ S, P.coeff (n-1) = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (he : ∀ A ⊆ S, (∀ P ∈ A, ∀ Q ∈ A, ∀ k < n,
      P.coeff (n-k) = Q.coeff (n-k)) → (A.card:ℝ) ≤ L) :
    (S.card:ℝ) ≤ (∏ j ∈ Icc 2 (n-1), exceptionalPrefixCost n D R j) * L := by
  classical
  refine exceptional_prefix_count S _ (fun j => by unfold exceptionalPrefixCost; positivity)
    hL ?_ he 2 le_rfl hn S (Subset.refl _) ?_
  · intro j hj hu A ha hc
    exact exceptional_prefix_choices (by omega) A (fun P hP => h P (ha hP)) hc
      (fun P hP => hR P (ha hP) j (mem_Icc.mpr ⟨hj,by omega⟩))
  · intro P hP Q hQ k hk
    interval_cases k
    · obtain ⟨hm,hd,_⟩ := h P hP
      obtain ⟨hm',hd',_⟩ := h Q hQ
      rw [Nat.sub_zero, ← hd, ← leadingCoeff,hm.leadingCoeff,hd,← hd',← leadingCoeff,hm'.leadingCoeff]
    · rw [ht P hP, ht Q hQ]

end Matrices
