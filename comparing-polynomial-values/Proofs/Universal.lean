module

public import Proofs.RationalInterval

/-! Simultaneous lower bounds for finitely many shifts, followed by diagonalization.
The tower height may be arbitrarily large relative to the interval index. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

lemma reject_shifts {P : ℤ[X]} (hp : Growth P) (fail : P.coeff 2 < 0)
    (w B N : ℕ) :
    ∃ t ≥ N, ∀ r ≤ w, t+B < length (input (P+C (r:ℤ)) t) := by
  by_contra! h
  have hh (t : ℕ) : ∃ r ≤ w, N ≤ t → length (input (P+C (r:ℤ)) t) ≤ t+B := by
    by_cases hn : N ≤ t
    · obtain ⟨r,l,a⟩ := h t hn
      exact ⟨r,l,fun _ => a⟩
    exact ⟨0,Nat.zero_le _,fun e => (hn e).elim⟩
  choose r hr cost using hh
  let F := fun t => P+C (r t:ℤ)
  let W := (range (w+1)).sup (fun x => weight (P+C (x:ℤ)))
  have size (t : ℕ) : weight (F t) ≤ W :=
    le_sup (f:=fun x : ℕ => weight (P+C (x:ℤ))) (mem_range.mpr (Nat.lt_succ_of_le (hr t)))
  have hl (t : ℕ) : (F t).leadingCoeff = P.leadingCoeff.toNat := by
    rw [show F t = _ from rfl,leadingCoeff_add_of_degree_lt' (degree_lt_degree
      (by rw [natDegree_C];exact hp.1)),Int.toNat_of_nonneg hp.2.le]
  obtain ⟨t,_,pos,_⟩ := recover_denominator (D:=1) (by decide) hp.1
    (by have := hp.2;omega : 0 < P.leadingCoeff.toNat) F (fun _ => natDegree_add_C)
    hl size B N ((eventually_ge_atTop N).mono fun t ht => ⟨_,(one_mul _).symm,cost t ht⟩)
  have e := pos 2
  simp only [F,coeff_add,coeff_C,show (2:ℕ) ≠ 0 by decide,ite_false,add_zero] at e
  exact fail.not_ge e

lemma wide_interval (F : Finset ℚ[X]) (w B N : ℕ) :
    ∃ n ≥ N, ∃ b l, Chain b l ∧ ∀ r ≤ w, l+B < length (n+r) ∧
      ∀ f ∈ F, 2 ≤ f.natDegree → 0 < f.leadingCoeff →
        ∀ m : ℕ, f.eval ((n+r:ℕ):ℚ) = m → Holds b l m := by
  classical
  obtain ⟨D,hD,G,g⟩ := progression_family F
  have ok : ∀ᶠ h : ℕ in atTop, ∀ r ∈ range (w+1), ∀ f ∈ F,
      Thick ((G r f).comp (Q.scaleRoots (h:ℤ))) :=
    (eventually_all_finset _).mpr fun r _ =>
      (eventually_all_finset _).mpr fun f _ => eventually_thick (g r f).1 (g r f).2.1
  obtain ⟨h,hh,hpos⟩ := (ok.and (eventually_gt_atTop 0)).exists
  let V := Q.scaleRoots (h:ℤ)
  have dv : V.natDegree = 4 := by rw [show V = _ from rfl,natDegree_scaleRoots,q4.2.1]
  have mv : V.Monic := (monic_scaleRoots_iff _).mpr q4.1
  let A := (range (w+1)).biUnion fun r => F.image fun f => (G r f).comp V
  have good : ∀ p ∈ A, Thick p := by
    intro p hp
    obtain ⟨r,hr,mem⟩ := mem_biUnion.mp hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp mem
    exact hh r hr f hf
  obtain ⟨E,hE⟩ := finite_append A good
  let P := C (D:ℤ)*V
  have hp : Growth P := by
    unfold P Growth
    rw [natDegree_C_mul (by omega),dv,leadingCoeff_mul,leadingCoeff_C,mv.leadingCoeff,mul_one]
    omega
  have bad : P.coeff 2 < 0 := by
    unfold P V
    rw [coeff_C_mul,coeff_scaleRoots,q4.2.2,q4.2.1,neg_one_mul]
    exact mul_neg_of_pos_of_neg (by omega) (neg_neg_of_pos (by positivity))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (tower_strict.tendsto_atTop.eventually
    (grow_input (by omega : 0 < V.natDegree) (by rw [mv.leadingCoeff];decide) N))
  obtain ⟨t,ht,lo⟩ := reject_shifts hp bad w (E+B) k
  have big : (N:ℤ) < V.eval (tower t:ℤ) := hk t ht
  let x := input V t
  have hx : (x:ℤ) = V.eval (tower t:ℤ) := Int.toNat_of_nonneg (by omega)
  obtain ⟨b,l,hb,hl,_,out⟩ := hE t
  refine ⟨D*x,(show N ≤ x by omega).trans (Nat.le_mul_of_pos_left _ hD),b,l,hb,fun r hr => ⟨?_,?_⟩⟩
  · have hg := lo r hr
    rw [show input (P+C (r:ℤ)) t = D*x+r by
      unfold P input
      rw [eval_add,eval_C,eval_mul,eval_C,←hx,←Nat.cast_mul,←Nat.cast_add,Int.toNat_natCast]] at hg
    omega
  intro f hf deg lc m ev
  have mem : (G r f).comp V ∈ A :=
    mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),mem_image_of_mem _ hf⟩
  obtain ⟨i,hi,ei⟩ := out _ mem
  refine ⟨i,hi,?_⟩
  rw [ei,input,eval_comp,←hx,(g r f).2.2 hf deg lc x m ev,Int.toNat_natCast]

lemma diagonal_intervals (w B N : ℕ → ℕ) :
    ∃ n : ℕ → ℕ, (∀ t, N t ≤ n t) ∧ ∀ F : Finset ℚ[X],
      (∀ f ∈ F, 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff) →
      ∀ᶠ t : ℕ in atTop, ∃ b l, Chain b l ∧ ∀ r ≤ w t, l+B t < length (n t+r) ∧
        ∀ f ∈ F, ∀ m : ℕ, f.eval ((n t+r:ℕ):ℚ) = m → Holds b l m := by
  classical
  let _ := countable_polynomials
  obtain ⟨p,hp⟩ := exists_surjective_nat ℚ[X]
  choose n hn h using fun t => wide_interval ((range (t+1)).image p) (w t) (B t) (N t)
  refine ⟨n,hn,fun F hF => ?_⟩
  have hh : ∀ᶠ t : ℕ in atTop, ∀ f ∈ F, f ∈ (range (t+1)).image p := by
    refine (eventually_all_finset _).mpr fun f _ => ?_
    obtain ⟨i,rfl⟩ := hp f
    filter_upwards [eventually_ge_atTop i] with t ht
    exact mem_image_of_mem _ (mem_range.mpr (by omega))
  filter_upwards [hh] with t ht
  obtain ⟨b,l,hb,c⟩ := h t
  exact ⟨b,l,hb,fun r hr => ⟨(c r hr).1,fun f hf =>
    (c r hr).2 f (ht _ hf) (hF f hf).1 (hF f hf).2⟩⟩

lemma log_ratio_le {t : ℕ} (ht : 4 ≤ t) :
    Real.logb 2 t / Real.logb 2 (Real.logb 2 t) ≤ t := by
  have a : 2 ≤ lg t := by
    have := lg_mono (by decide : 0 < 2^2) (show 2^2 ≤ t from ht)
    rw [lg_pow,lg_two,mul_one] at this
    exact_mod_cast this
  have b : 1 ≤ Real.logb 2 (lg t) := by
    have e := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ) < 2) a
    simpa [Real.logb_self_eq_one] using e
  have c := lg_mono (by omega : 0 < t) (Nat.lt_two_pow_self (n:=t)).le
  rw [lg_pow,lg_two,mul_one] at c
  exact (div_le_self (by linarith : 0 ≤ lg t) b).trans c

end PolyPowers
