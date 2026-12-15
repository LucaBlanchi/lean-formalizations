module

public import Matrices.ExceptionalQ
public import Mathlib.FieldTheory.Galois.Infinite
public import Matrices.ExceptionalPairBound
public import Mathlib.Analysis.Complex.Basic
public import Matrices.ExceptionalFixed

@[expose] public section

namespace Matrices
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

structure CriticalCollision (f : K[X]) (u v : K) : Prop where
  left : f.derivative.eval u = 0
  right : f.derivative.eval v = 0
  value : f.eval u = f.eval v
  repeated : u = v → f.derivative.derivative.eval u = 0

theorem exceptional_collision (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} (hn : 2 ≤ n) (g : ℤ[X]) (hm : g.Monic) (hd : g.natDegree = n)
    (hq : sieveResultant (exceptionalCritical n g) = 0) :
    ∃ u v : K, CriticalCollision (g.map (algebraMap ℤ K)) u v := by
  classical
  let ψ := algebraMap ℤ K
  let f := g.map ψ
  let P := exceptionalCritical n g
  have hf : f.Monic := hm.map ψ
  have hf' : f.natDegree = n := (hm.natDegree_map ψ).trans hd
  have hn' : (n:K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hi : Function.Injective ψ := Int.cast_injective
  have hD : f.derivative ≠ 0 := by
    intro he
    have hh := (exceptional_derivative_degree hf hf' hn').2
    rw [he,leadingCoeff_zero] at hh
    exact hn' hh.symm
  have hp : P.map ψ ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff hi]
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [(exceptionalCritical_int (by omega) g hm hd).1]
    omega
  have hR : resultant (P.map ψ) (P.map ψ).derivative = 0 := by
    rw [derivative_map,natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
      resultant_map_map]
    exact (congrArg ψ hq).trans (map_zero ψ)
  have hsep : ¬ (P.map ψ).roots.Nodup := by
    rw [nodup_roots_iff_of_splits hp (IsAlgClosed.splits _)]
    exact (resultant_eq_zero_iff.mp hR).2
  have hs : (P.map ψ).roots = f.derivative.roots.map (fun x => -f.eval x) := by
    let s := f.derivative.roots.map (fun x => -f.eval x)
    have he : P.map ψ = C ((n:K)^n) * (s.map (fun x => X - C x)).prod := by
      unfold P
      rw [exceptionalCritical_map,exceptionalCritical_roots hf hf' hn' (IsAlgClosed.splits _)]
      simp [s,f]
    rw [he,roots_C_mul _ (pow_ne_zero _ hn'),roots_multiset_prod_X_sub_C]
  rw [hs] at hsep
  by_cases h : f.derivative.roots.Nodup
  · rw [Multiset.nodup_map_iff_inj_on h] at hsep
    push Not at hsep
    obtain ⟨u,hu,v,hv,he,hne⟩ := hsep
    exact ⟨u,v,(mem_roots hD).mp hu,(mem_roots hD).mp hv,neg_injective he,
      fun heq => (hne heq).elim⟩
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨u,hu⟩ := h
  rw [count_roots] at hu
  obtain ⟨hl,hr⟩ := (one_lt_rootMultiplicity_iff_isRoot hD).mp hu
  exact ⟨u,u,hl,hl,rfl,fun _ => hr⟩

theorem critical_order {f : K[X]} (hd : f.derivative ≠ 0) {u : K}
    (hu : f.derivative.eval u = 0) :
    ∃ k ≤ f.natDegree, (derivative^[k] f).eval u = 0 ∧
      (derivative^[k+1] f).eval u ≠ 0 := by
  classical
  let k := rootMultiplicity u f.derivative
  have hk : 0 < k := (rootMultiplicity_pos hd).mpr hu
  have hu' : k ≤ f.natDegree := by
    unfold k
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans (f.derivative.card_roots'.trans
      ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))
  refine ⟨k,hu',?_,?_⟩
  · have he := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (show k-1 < f.derivative.rootMultiplicity u by change k-1 < k;omega)
    rw [show k = k-1+1 by omega,Function.iterate_succ_apply]
    exact he
  rw [Function.iterate_succ_apply]
  intro hx
  have hh (i : ℕ) (hi : i ≤ k) : (derivative^[i] f.derivative).IsRoot u := by
    rcases hi.eq_or_lt with rfl|h
    · exact hx
    · exact isRoot_iterate_derivative_of_lt_rootMultiplicity h
  have hz : k < k := lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
    hd hh (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k))
  exact lt_irrefl _ hz

end Matrices

namespace Matrices
open Polynomial

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem CriticalCollision.conjugate {g : ℤ[X]} {u v : K}
    (h : CriticalCollision (g.map (algebraMap ℤ K)) u v) (σ : Gal(K/ℚ)) :
    CriticalCollision (g.map (algebraMap ℤ K)) (σ u) (σ v) := by
  have he (f : ℤ[X]) (x : K) :
      eval (σ x) (f.map (algebraMap ℤ K)) = σ (eval x (f.map (algebraMap ℤ K))) := by
    rw [eval_map_algebraMap,eval_map_algebraMap]
    exact aeval_algHom_apply (σ.toAlgHom.restrictScalars ℤ) x f
  obtain ⟨hl,hr,hv,hd⟩ := h
  simp only [derivative_map] at hl hr hd
  refine ⟨?_,?_,?_,fun h' => ?_⟩
  · rw [derivative_map,he,hl,map_zero]
  · rw [derivative_map,he,hr,map_zero]
  · rw [he,he,hv]
  · rw [derivative_map,derivative_map,he,hd (σ.injective h'),map_zero]

theorem exceptional_fixed_integer [IsGalois ℚ K] {x : K} (hi : IsIntegral ℤ x)
    (h : ∀ σ : Gal(K/ℚ), σ x = x) : ∃ z : ℤ, x = z := by
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr h
  rw [← hr] at hi ⊢
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hi)
  exact ⟨z,by rw [← hz];simp⟩

omit [Algebra ℚ K] in
theorem exceptional_critical_integral {n : ℕ} (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) {x : K}
    (h : (g.map (algebraMap ℤ K)).derivative.eval x = 0) : IsIntegral ℤ ((n:K)*x) := by
  rw [derivative_map, eval_map_algebraMap] at h
  have hi := isIntegral_leadingCoeff_smul g.derivative x h
  simpa [leadingCoeff_derivative,hm.leadingCoeff,hd,zsmul_eq_mul] using hi

theorem exceptional_orbit [IsGalois ℚ K] {n : ℕ} (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) {u v : K}
    (h : CriticalCollision (g.map (algebraMap ℤ K)) u v) :
    (∃ s t : ℤ, (n:K)*(u+v) = s ∧ (n:K)^2*(u*v) = t) ∨
    (∃ (l : ℕ) (u' v' : K), (l = 2 ∨ l = 3) ∧
      CriticalCollision (g.map (algebraMap ℤ K)) u' v' ∧
      (u = v ↔ u' = v') ∧
      exceptionalPairWeight l u v ≠ exceptionalPairWeight l u' v') := by
  classical
  by_cases hh : ∃ (l : ℕ) (σ : Gal(K/ℚ)), (l = 2 ∨ l = 3) ∧
      exceptionalPairWeight l u v ≠ exceptionalPairWeight l (σ u) (σ v)
  · obtain ⟨l,σ,hl,hσ⟩ := hh
    exact Or.inr ⟨l,σ u,σ v,hl,h.conjugate σ,σ.injective.eq_iff.symm,hσ⟩
  push Not at hh
  have hu := exceptional_critical_integral g hm hd h.left
  have hv := exceptional_critical_integral g hm hd h.right
  have hs (σ : Gal(K/ℚ)) : u+v = σ u+σ v := hh 2 σ (.inl rfl)
  have ht (σ : Gal(K/ℚ)) : u*v = σ u*σ v := by
    have he := hh 3 σ (.inr rfl)
    simp [exceptionalPairWeight] at he
    linear_combination congrArg (fun z : K => z^2) (hs σ) - he
  obtain ⟨s,hs'⟩ := exceptional_fixed_integer (hu.add hv)
    (fun σ => by rw [← mul_add,map_mul,map_natCast,map_add,← hs])
  obtain ⟨t,ht'⟩ := exceptional_fixed_integer (hu.mul hv)
    (fun σ => by rw [mul_mul_mul_comm,map_mul,map_mul,map_natCast,map_mul,← ht])
  exact Or.inl ⟨s,t,by rw [mul_add,hs'],by rw [← ht'];ring⟩

end Matrices

namespace Matrices
open Polynomial Finset

/-- A coarse weighted Cauchy bound. -/
theorem exceptional_root_size {n : ℕ} (f : ℂ[X]) (hd : f.natDegree = n)
    (hl : 1 ≤ ‖f.coeff n‖) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (hc : ∀ i < n, ‖f.coeff i‖ ≤ A*T^(n-i)) {z : ℂ} (hz : f.eval z = 0) :
    ‖z‖ ≤ (n*A+1)*T := by
  by_contra! h
  have ht0 : 0 < T := by linarith
  have hu : T ≤ ‖z‖ := le_trans (le_mul_of_one_le_left ht0.le
    (le_add_of_nonneg_left (by positivity))) h.le
  have hz0 := ht0.trans_le hu
  have hh (i : ℕ) (hi : i ∈ range n) :
      ‖f.coeff i * z^i‖ * ‖z‖ ≤ (A*T)*‖z‖^n := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hc i hi') (by positivity)) hz0.le) ?_
    have he : T^(n-i) = T*T^(n-i-1) := by
      conv_lhs => rw [show n-i = n-i-1+1 by omega,pow_succ']
    rw [he,← mul_assoc, mul_assoc (A*T), mul_assoc (A*T)]
    calc
      _ ≤ A*T*(‖z‖^(n-i-1) * ‖z‖^i * ‖z‖) := by gcongr
      _ = _ := by rw [← pow_add,← pow_succ,show n-i-1+i+1=n by omega]
  rw [eval_eq_sum_range,hd,sum_range_succ] at hz
  have he := norm_sum_le (range n) (fun i => f.coeff i * z^i)
  rw [eq_neg_of_add_eq_zero_left hz,norm_neg,norm_mul,norm_pow] at he
  have hs := mul_le_mul_of_nonneg_right he hz0.le
  rw [sum_mul] at hs
  have hv := hs.trans (sum_le_sum hh)
  rw [sum_const,card_range,nsmul_eq_mul] at hv
  have hw := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (pow_nonneg hz0.le n) hl) hz0.le).trans hv
  exact (not_lt.mpr hw) (by nlinarith [mul_lt_mul_of_pos_left h (pow_pos hz0 n), mul_pos ht0 (pow_pos hz0 n)])

end Matrices

namespace Matrices
open Polynomial

noncomputable def exceptionalRadius (n : ℕ) (A : ℝ) :=
  ((n-1:ℕ):ℝ) * (A*n) + 1

theorem exceptional_critical_size {K : Type*} [Field K] [Algebra ℚ K]
    (φ : K →ₐ[ℚ] ℂ) {n : ℕ} (hn : 2 ≤ n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (hc : ∀ i ≤ n, |(g.coeff i:ℝ)| ≤ A*T^(n-i)) {z : K}
    (hz : (g.map (algebraMap ℤ K)).derivative.eval z = 0) :
    ‖φ z‖ ≤ exceptionalRadius n A*T := by
  let ψ := algebraMap ℤ ℂ
  let f := g.map ψ
  have hh := exceptional_derivative_degree (hm.map ψ) ((hm.natDegree_map ψ).trans hd)
    (by exact_mod_cast (by omega : n ≠ 0))
  have hl : 1 ≤ ‖f.derivative.coeff (n-1)‖ := by
    rw [← hh.1, ← leadingCoeff, hh.2, Complex.norm_natCast]
    exact_mod_cast (by omega : 1 ≤ n)
  have he : f.derivative.eval (φ z) = 0 := by
    rw [derivative_map,eval_map_algebraMap] at hz
    unfold f ψ
    rw [derivative_map,eval_map_algebraMap]
    exact (aeval_algHom_apply (φ.restrictScalars ℤ) z g.derivative).trans
      ((congrArg φ hz).trans (map_zero φ))
  refine exceptional_root_size f.derivative hh.1 hl (by positivity : 0 ≤ A*n) ht ?_ he
  intro i hi
  rw [coeff_derivative, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast]
  have hb : ‖f.coeff (i+1)‖ ≤ A*T^(n-1-i) := by
    unfold f ψ
    rw [coeff_map]
    simpa [show n-(i+1) = n-1-i by omega] using hc (i+1) (by omega)
  rw [mul_right_comm A]
  exact mul_le_mul hb (by exact_mod_cast (by omega : i+1 ≤ n))
    (by positivity) (by have := zero_le_one.trans ht; positivity)

end Matrices

namespace Matrices
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma critical_double_dvd {f : K[X]} {u : K} (hu : f.eval u = 0)
    (hd : f.derivative.eval u = 0) : (X - C u)^2 ∣ f := by
  by_cases hf : f = 0
  · simp [hf]
  exact (le_rootMultiplicity_iff hf).mp ((one_lt_rootMultiplicity_iff_isRoot hf).mpr ⟨hu,hd⟩)

open scoped Classical in
theorem critical_common_unique {f g : K[X]} {u v : K}
    (hf : CriticalCollision f u v) (hg : CriticalCollision g u v)
    (hc : f.coeff 0 = g.coeff 0)
    (hd : (f-g).natDegree ≤ if u=v then 2 else 3) : f=g := by
  let p := f-g
  have hp : p.coeff 0 = 0 := by rw [coeff_sub,hc,sub_self]
  have hu : p.derivative.eval u = 0 := by
    rw [derivative_sub,eval_sub,hf.left,hg.left,sub_self]
  apply sub_eq_zero.mp
  suffices hh : p.derivative = 0 by
    exact (eq_C_of_derivative_eq_zero hh).trans (by rw [hp,map_zero])
  by_cases h : u=v
  · have h2 : p.derivative.derivative.eval u = 0 := by
      rw [derivative_sub,derivative_sub,eval_sub,hf.repeated h,hg.repeated h,sub_self]
    by_contra hn
    have hh := natDegree_le_of_dvd (critical_double_dvd hu h2) hn
    rw [natDegree_pow,natDegree_X_sub_C] at hh
    rw [ite_eq_left h] at hd
    have ht := natDegree_derivative_le p
    change p.natDegree ≤ 2 at hd
    omega
  rw [ite_eq_right h] at hd
  let q := p-C (p.eval u)
  have he : q.derivative = p.derivative := by simp [q]
  rw [← he]
  have hv : q.derivative.eval v = 0 := by
    rw [he,derivative_sub,eval_sub,hf.right,hg.right,sub_self]
  have h1 : q.eval u = 0 := by simp [q]
  have h2 : q.eval v = 0 := by simp [q,p,hf.value,hg.value]
  by_cases hz : q=0
  · rw [hz,derivative_zero]
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have hdiv := hcop.pow.mul_dvd (critical_double_dvd h1 (he.symm ▸ hu))
    (critical_double_dvd h2 hv)
  have hh := natDegree_le_of_dvd hdiv hz
  rw [natDegree_mul (pow_ne_zero _ (monic_X_sub_C u).ne_zero) (pow_ne_zero _ (monic_X_sub_C v).ne_zero), natDegree_pow,natDegree_pow,
    natDegree_X_sub_C,natDegree_X_sub_C] at hh
  have ht : q.natDegree ≤ 3 := (natDegree_sub_le _ _).trans (max_le hd (by simp))
  omega

end Matrices

namespace Matrices
open Polynomial Finset

abbrev CriticalPoints := Fin 2 × Fin 2

def criticalFirst (i : Fin 2) : CriticalPoints := (i,0)
def criticalSecond (b : Bool) (i : Fin 2) : CriticalPoints := (i, if b then 0 else 1)

variable {K : Type*} [Field K] [CharZero K]

structure CriticalPairData (p : K[X]) (l : ℕ) (b : Bool) (z : CriticalPoints → K) : Prop where
  collision : ∀ i, CriticalCollision p (z (criticalFirst i)) (z (criticalSecond b i))
  distinct : ∀ i, criticalFirst i ≠ criticalSecond b i →
    z (criticalFirst i) ≠ z (criticalSecond b i)
  weight : exceptionalPairWeight l (z (criticalFirst 0)) (z (criticalSecond b 0)) ≠
    exceptionalPairWeight l (z (criticalFirst 1)) (z (criticalSecond b 1))
  root : ∀ j, p.derivative.eval (z j) = 0

def HasCriticalPair (p : K[X]) (l : ℕ) : Prop :=
  ∃ (b : Bool) (z : CriticalPoints → K), CriticalPairData p l b z

omit [CharZero K] in
theorem critical_pair_data {p : K[X]} {u v u' v' : K} {l : ℕ}
    (h : CriticalCollision p u v) (h' : CriticalCollision p u' v')
    (he : u = v ↔ u' = v') (hw : exceptionalPairWeight l u v ≠ exceptionalPairWeight l u' v') :
    HasCriticalPair p l := by
  let z (j : CriticalPoints) := if j.1 = 0 then (if j.2 = 0 then u else v)
    else (if j.2 = 0 then u' else v')
  have hz (j : CriticalPoints) : p.derivative.eval (z j) = 0 := by
    unfold z
    split <;> split
    · exact h.left
    · exact h.right
    · exact h'.left
    · exact h'.right
  by_cases hu : u = v
  · have hu' := he.mp hu
    subst v v'
    refine ⟨true,z,?_,?_,?_,hz⟩
    · intro i
      fin_cases i
      · exact h
      · exact h'
    · intro i
      simp [criticalFirst,criticalSecond]
    · exact hw
  refine ⟨false,z,?_,?_,hw,hz⟩
  · intro i
    fin_cases i
    · exact h
    · exact h'
  · intro i _
    fin_cases i
    · exact hu
    · exact mt he.mpr hu

def CriticalRegularData (p : K[X]) (l : ℕ) (b : Bool) (k : CriticalPoints → ℕ)
    (x : CriticalIndex CriticalPoints → K) : Prop :=
  let f := exceptionalPencil p l (x (.inl 0)) (x (.inl 1))
  CriticalPairData f l b (fun j => x (.inr j)) ∧ ∀ j,
    (derivative^[k j] f).eval (x (.inr j)) = 0 ∧
    (derivative^[k j + 1] f).eval (x (.inr j)) ≠ 0

omit [CharZero K] in
theorem critical_pair_card {n l : ℕ} (p : K[X]) (b : Bool) (k : CriticalPoints → ℕ)
    (hl : l = 2 ∨ l = 3) (hu : l ≤ n) (hp : p.natDegree ≤ n)
    (S : Finset (CriticalIndex CriticalPoints → K)) (h : ∀ x ∈ S, CriticalRegularData p l b k x) :
    S.card ≤ (6*(n+1)+1)^6 := by
  have hh : S.card ≤ ((2+Fintype.card CriticalPoints)*(n+1)+1)^(2+Fintype.card CriticalPoints) := by
    refine exceptional_pair_bound p k hl hu hp criticalFirst (criticalSecond b) S ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx i
      have hh := (h x hx).1.collision i
      unfold exceptionalPairRow
      split
      · rw [exceptionalJet_eval]
        exact hh.left
      rw [map_sub,exceptionalJet_eval,exceptionalJet_eval]
      exact sub_eq_zero.mpr hh.value
    · intro x hx i
      rw [exceptionalJet_eval]
      exact ((h x hx).2 i).1
    · intro x hx i
      rw [exceptionalJet_eval]
      exact ((h x hx).2 i).2
    · intro x hx i
      rw [exceptionalJet_eval]
      exact (h x hx).1.root i
    · intro x hx i he
      rw [exceptionalJet_eval]
      exact ((h x hx).1.collision i).repeated (congrArg (fun j => x (.inr j)) he)
    · exact fun x hx => (h x hx).1.distinct
    · exact fun x hx => (h x hx).1.weight
  simpa [CriticalPoints] using hh

end Matrices

namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K]

def criticalPairBound (n : ℕ) := 2 * (n+1)^4 * (6*(n+1)+1)^6

theorem exceptional_pair_count {n l : ℕ} (p : K[X])
    (hl : l = 2 ∨ l = 3) (hu : l ≤ n) (hp : p.natDegree ≤ n)
    (S : Finset (K × K))
    (h : ∀ a ∈ S, let f := exceptionalPencil p l a.1 a.2
      f.natDegree = n ∧ HasCriticalPair f l) :
    S.card ≤ criticalPairBound n := by
  classical
  let J := Bool × (CriticalPoints → Fin (n+1))
  let I := CriticalIndex CriticalPoints
  have hh (a : ↥S) : ∃ (j : J) (x : I → K), CriticalRegularData p l j.1
      (fun i => (j.2 i).val) x ∧ x (.inl 0) = a.val.1 ∧ x (.inl 1) = a.val.2 := by
    obtain ⟨hd,b,z,hz⟩ := h _ a.property
    let f := exceptionalPencil p l a.val.1 a.val.2
    have hg : f.derivative ≠ 0 := derivative_ne_zero.mpr (hd.trans_ne (by omega))
    choose k hk he using fun i => critical_order hg (hz.root i)
    let t (i : CriticalPoints) : Fin (n+1) := ⟨k i, Nat.lt_succ_of_le ((hk i).trans_eq hd)⟩
    exact ⟨(b,t),Sum.elim ![a.val.1,a.val.2] z,⟨hz,he⟩,rfl,rfl⟩
  choose j x hx he using hh
  have hi : Function.Injective x := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact (he a).1.symm.trans ((congrFun hab (.inl 0)).trans (he b).1)
    · exact (he a).2.symm.trans ((congrFun hab (.inl 1)).trans (he b).2)
  let U (y : J) := (univ.filter fun a => j a = y).image x
  have hU (y : J) : (U y).card ≤ (6*(n+1)+1)^6 := by
    apply critical_pair_card p y.1 (fun i => (y.2 i).val) hl hu hp
    intro z hZ
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hZ
    rw [← (mem_filter.mp ha).2]
    exact hx a
  have hs : univ.image x ⊆ univ.biUnion U := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨j a,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  have hv := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum (fun y _ => hU y)))
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,sum_const] at hv
  simpa [criticalPairBound,J,CriticalPoints,Fintype.card_fun] using hv

end Matrices

namespace Matrices
open Polynomial Finset

theorem exceptional_integer_count (S : Finset ℤ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ a ∈ S, |(a:ℝ)| ≤ R) : (S.card:ℝ) ≤ 2*R+2 := by
  have he := exceptional_choices (c := 1) (by omega) S h
  have hh : ((S.image fun a : ℤ => (a:ZMod 1)).card:ℝ) ≤ 1 := by
    exact_mod_cast card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
  refine he.trans ((mul_le_of_le_one_left (by positivity) hh).trans ?_)
  unfold exceptionalLength
  push_cast
  rw [div_one]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem exceptional_mask (S : Finset ℤ[X]) (s : Finset ℕ) {n : ℕ} {A T : ℝ}
    (ha : 0 ≤ A) (ht : 1 ≤ T)
    (h : ∀ P ∈ S, ∀ i ∈ s, |(P.coeff i:ℝ)| ≤ A*T^(n-i))
    {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ U ⊆ S, U.Nonempty → (∀ P ∈ U, ∀ Q ∈ U, ∀ i ∈ s, P.coeff i = Q.coeff i) →
      (U.card:ℝ) ≤ L) :
    (S.card:ℝ) ≤ ((2*A+2)^s.card * T^(∑ i ∈ s, (n-i))) * L := by
  classical
  have ht0 := zero_le_one.trans ht
  let f (P : ℤ[X]) (i : ↥s) := P.coeff i.val
  let V := S.image f
  let U (i : ↥s) := S.image (fun P => P.coeff i.val)
  choose g hg he using fun x : ↥V => mem_image.mp x.property
  let w (x : ↥V) (i : ↥s) : ↥(U i) := ⟨(g x).coeff i.val,mem_image_of_mem _ (hg x)⟩
  have hi : Function.Injective w := by
    intro x y heq
    apply Subtype.ext
    rw [← he, ← he]
    exact funext fun i => congrArg Subtype.val (congrFun heq i)
  have hc := Fintype.card_le_of_injective w hi
  rw [Fintype.card_pi,Fintype.card_coe] at hc
  simp only [Fintype.card_coe] at hc
  refine le_trans (exceptional_fibres S f (L := L) ?_) (mul_le_mul_of_nonneg_right ?_ hl)
  · intro b hb
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hb
    refine hf _ (filter_subset _ _) ⟨P,mem_filter.mpr ⟨hP,rfl⟩⟩ ?_
    intro Q hQ R hR i hi
    exact congrFun ((mem_filter.mp hQ).2.trans (mem_filter.mp hR).2.symm) ⟨i,hi⟩
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_prod]
  refine le_trans (b := ∏ i : ↥s, ((2*A+2)*T^(n-i.val))) ?_ ?_
  · apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    intro i _
    refine le_trans (exceptional_integer_count (U i) (R := A*T^(n-i.val)) (by positivity) ?_) ?_
    · intro a ha'
      obtain ⟨P,hP,rfl⟩ := mem_image.mp ha'
      exact h P hP i.val i.property
    linarith [one_le_pow₀ (n := n-i.val) ht]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,prod_pow_eq_pow_sum,
    ← s.sum_attach (fun i => n-i)]
  simp

end Matrices

namespace Matrices
open Polynomial Finset

def exceptionalMask (n : ℕ) (E : Finset ℕ) := Icc 0 (n-2) \ E

lemma exceptional_mask_weight {n : ℕ} (hn : 5 ≤ n) {E : Finset ℕ} (hE : E ⊆ Icc 0 (n-2)) :
    (∑ i ∈ exceptionalMask n E, (n-i)) + (∑ i ∈ E, (n-i)) = n*(n-1)/2-1+n := by
  rw [exceptionalMask,sum_sdiff hE]
  have he : (∑ i ∈ Icc 0 (n-2), (n-i)) = ∑ i ∈ Icc 2 n,i := by
    refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    · intro i hi j hj hh
      rw [mem_Icc] at hi hj
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨n-j,mem_Icc.mpr (by omega),by omega⟩
    · intros
      rfl
  have hh : Icc 2 n = insert n (Icc 2 (n-1)) := by
    ext x; simp only [mem_Icc,mem_insert]; omega
  rw [he,hh,sum_insert (by simp;omega), ← exceptional_exponent (by omega : 2 ≤ n)]
  omega

structure ExceptionalCentered (n : ℕ) (A T : ℝ) (P : ℤ[X]) : Prop where
  monic : P.Monic
  degree : P.natDegree = n
  traceZero : P.coeff (n-1) = 0
  coeff : ∀ i ≤ n, |(P.coeff i:ℝ)| ≤ A*T^(n-i)

theorem exceptional_mask_count {n : ℕ} (hn : 5 ≤ n) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalCentered n A T P)
    (E : Finset ℕ) (hE : E ⊆ Icc 0 (n-2)) {k : ℕ}
    (hk : n+k ≤ ∑ i ∈ E, (n-i))
    {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ U ⊆ S, U.Nonempty → (∀ P ∈ U, ∀ Q ∈ U, ∀ i ∉ E, P.coeff i = Q.coeff i) →
      (U.card:ℝ) ≤ L*T^k) :
    (S.card:ℝ) ≤ (2*A+2)^n * L * T^(n*(n-1)/2-1) := by
  classical
  have ht0 := zero_le_one.trans ht
  have hf' (U : Finset ℤ[X]) (hu : U ⊆ S) (hne : U.Nonempty)
      (hc : ∀ P ∈ U, ∀ Q ∈ U, ∀ i ∈ exceptionalMask n E, P.coeff i = Q.coeff i) :
      (U.card:ℝ) ≤ L*T^k := by
    apply hf U hu hne
    intro P hP Q hQ i hi
    have hp := h P (hu hP)
    have hq := h Q (hu hQ)
    by_cases hz : i ≤ n-2
    · exact hc P hP Q hQ i (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hz⟩,hi⟩)
    by_cases hv : i = n-1
    · rw [hv,hp.traceZero,hq.traceZero]
    by_cases hw : i = n
    · rw [hw,← hp.degree,← leadingCoeff,hp.monic.leadingCoeff,hp.degree,← hq.degree,
        ← leadingCoeff,hq.monic.leadingCoeff]
    rw [coeff_eq_zero_of_natDegree_lt (p := P) (by rw [hp.degree]; omega),
      coeff_eq_zero_of_natDegree_lt (p := Q) (by rw [hq.degree];omega)]
  have he := exceptional_mask_weight hn hE
  have hs : (exceptionalMask n E).card ≤ n := by
    refine le_trans (card_le_card (show exceptionalMask n E ⊆ Icc 0 (n-2) from sdiff_subset)) ?_
    rw [Nat.card_Icc];omega
  refine le_trans (exceptional_mask S _ ha ht (n := n) ?_ (by positivity) hf') ?_
  · intro P hP i hi
    exact (h P hP).coeff i ((mem_Icc.mp (mem_sdiff.mp hi).1).2.trans (Nat.sub_le _ _))
  rw [mul_mul_mul_comm,← pow_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hs) hl)
    (pow_le_pow_right₀ ht (by omega)) (by positivity) (by positivity)

end Matrices

namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K]

noncomputable def exceptionalCut (P : K[X]) (l : ℕ) :=
  P-C (P.coeff 1)*X-C (P.coeff l)*X^l


theorem exceptional_cut_degree {n : ℕ} (p : K[X]) {l : ℕ} (hl : 1 ≤ l)
    (hu : l ≤ n) (hp : p.natDegree ≤ n) : (exceptionalCut p l).natDegree ≤ n := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le hp ?_)) ?_
  · simpa using (natDegree_mul_le (p := C (p.coeff 1)) (q := X)).trans
      (show (C (p.coeff 1)).natDegree + (X : K[X]).natDegree ≤ n by simpa using hl.trans hu)
  exact natDegree_mul_le.trans (by simpa using hu)


theorem exceptional_cut_eq {l : ℕ} (hl : 1 < l) (p q : K[X])
    (h : ∀ i ∉ ({1,l} : Finset ℕ), p.coeff i = q.coeff i) :
    exceptionalCut p l = exceptionalCut q l := by
  ext i
  simp only [exceptionalCut,coeff_sub,coeff_C_mul,coeff_X]
  by_cases hi : i=1
  · simp [hi,hl.ne]
  by_cases hj : i=l
  · simp [hj,hl.ne]
  simp [Ne.symm hi,hj,h i (by simp [hi,hj])]

theorem exceptional_moving (K : Type*) [Field K] [CharZero K] {n l : ℕ} (hn : 5 ≤ n)
    (hl : l=2 ∨ l=3) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalCentered n A T P)
    (hpair : ∀ P ∈ S, HasCriticalPair ((verticalBase P).map (algebraMap ℤ K)) l) :
    (S.card:ℝ) ≤ (2*A+2)^n * criticalPairBound n * T^(n*(n-1)/2-1) := by
  classical
  refine exceptional_mask_count hn ha ht S h {1,l} ?_ (k := 0) ?_ (Nat.cast_nonneg _) ?_
  · intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rw [mem_Icc];omega
  · rw [sum_insert (by simp;omega),sum_singleton]; omega
  intro U hu hne hc
  obtain ⟨P,hP⟩ := hne
  let f (Q : ℤ[X]) := (verticalBase Q).map (algebraMap ℤ K)
  let p := exceptionalCut (f P) l
  let v (Q : ℤ[X]) := ((f Q).coeff 1,(f Q).coeff l)
  have he (Q : ℤ[X]) (hQ : Q ∈ U) :
      exceptionalPencil p l (v Q).1 (v Q).2 = f Q := by
    have hh : p = exceptionalCut (f Q) l := by
      refine exceptional_cut_eq (by omega) _ _ ?_
      intro i hi
      simp only [f,coeff_map,verticalBase,coeff_sub,hc P hP Q hQ i hi,
        hc P hP Q hQ 0 (by simp;omega)]
    rw [hh]
    unfold v exceptionalCut exceptionalPencil
    simp only
    ring
  have hd (Q : ℤ[X]) (hQ : Q ∈ U) : (f Q).natDegree = n := by
    unfold f verticalBase
    rw [natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ K) from Int.cast_injective),
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,(h Q (hu hQ)).degree];omega),
      (h Q (hu hQ)).degree]
  have hi : Set.InjOn v U := by
    intro Q hQ R hR heq
    have hf := (he Q hQ).symm.trans (by rw [heq,he R hR] : _ = f R)
    have hv := Polynomial.map_injective (algebraMap ℤ K) Int.cast_injective hf
    exact (verticalBase_recover Q).symm.trans (by rw [hv,hc Q hQ R hR 0 (by simp;omega),verticalBase_recover])
  rw [pow_zero,mul_one,← card_image_of_injOn hi,Nat.cast_le]
  apply exceptional_pair_count p hl (by omega) (exceptional_cut_degree _ (by omega)
    (by omega) (hd P hP).le)
  intro x hx
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hx
  rw [he Q hQ]
  exact ⟨hd Q hQ,hpair Q (hu hQ)⟩

end Matrices

namespace Matrices
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K]

def rationalMask (b : Bool) : Finset ℕ := if b then {1,2} else {1,2,3}

def RationalCollision (K : Type*) [Field K] [CharZero K] (n : ℕ) (b : Bool) (P : ℤ[X]) : Prop :=
  ∃ (u v : K) (s t : ℤ), CriticalCollision ((verticalBase P).map (algebraMap ℤ K)) u v ∧
    (u = v ↔ b = true) ∧ (n:K)*(u+v) = s ∧ (n:K)^2*(u*v) = t

omit [CharZero K] in
theorem critical_swap {p : K[X]} {u v : K} (h : CriticalCollision p u v) :
    CriticalCollision p v u :=
  ⟨h.right,h.left,h.value.symm,fun he => by rw [he];exact h.repeated he.symm⟩

theorem critical_key_unique {n : ℕ} (hn : 5 ≤ n) {b : Bool}
    {P Q : ℤ[X]} {u v r s : K}
    (h : CriticalCollision ((verticalBase P).map (algebraMap ℤ K)) u v)
    (h' : CriticalCollision ((verticalBase Q).map (algebraMap ℤ K)) r s)
    (hb : u = v ↔ b = true) (hb' : r = s ↔ b = true)
    (hs : (n:K)*(u+v) = (n:K)*(r+s))
    (ht : b = false → (n:K)^2*(u*v) = (n:K)^2*(r*s))
    (he : ∀ i ∉ rationalMask b, P.coeff i = Q.coeff i) : P=Q := by
  classical
  have hn' : (n:K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have heq := mul_left_cancel₀ hn' hs
  have hp : u*v = r*s := by
    cases b
    · exact mul_left_cancel₀ (pow_ne_zero _ hn') (ht rfl)
    · have h1 := hb.mpr rfl
      have h2 := hb'.mpr rfl
      subst v s
      have : u=r := by linear_combination heq / 2
      rw [this]
  have hor : (u-r)*(u-s) = 0 := by linear_combination u*heq - hp
  have hQ : CriticalCollision ((verticalBase Q).map (algebraMap ℤ K)) u v := by
    rcases mul_eq_zero.mp hor with h1|h1
    · have h2 := sub_eq_zero.mp h1
      subst r
      rw [add_left_cancel heq]
      exact h'
    have h2 := sub_eq_zero.mp h1
    subst s
    rw [add_comm r u] at heq
    rw [add_left_cancel heq]
    exact critical_swap h'
  have hc : P.coeff 0 = Q.coeff 0 := he 0 (by cases b <;> simp [rationalMask])
  have hg : verticalBase P = verticalBase Q := by
    apply Polynomial.map_injective (algebraMap ℤ K) Int.cast_injective
    refine critical_common_unique h hQ (by simp [verticalBase]) ?_
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hu : i ∉ rationalMask b := by
      cases b
      · rw [ite_eq_right (mt hb.mp (by decide))] at hi
        simp [rationalMask];omega
      rw [ite_eq_left (hb.mpr rfl)] at hi
      simp [rationalMask];omega
    simp only [coeff_sub,coeff_map,verticalBase,he i hu,hc,sub_self]
  exact (verticalBase_recover P).symm.trans (by rw [hg,hc,verticalBase_recover])

end Matrices
