module

public import Proofs.Dilate

/-! A qualitative integral version of Theorem 6.2. The family and
interval width are fixed in advance. The gap tends to infinity along
a single monic parametrization. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

lemma Thick.at_tower {P : ℤ[X]} (h : Thick P) (t : ℕ) :
    0 < P.eval (tower t : ℤ) := by
  rw [eval_eq_sum_range]
  refine sum_pos' (fun j _ => mul_nonneg (h.pos _) (by positivity)) ⟨0,by simp,?_⟩
  simpa using h _ (Nat.zero_le _)

lemma finite_append (A : Finset ℤ[X]) (ok : ∀ p ∈ A, Thick p) :
    ∃ B, ∀ t : ℕ, ∃ b l, Chain b l ∧ l ≤ t+B ∧
      (∀ j ≤ t, Holds b l (tower j)) ∧ ∀ p ∈ A, Holds b l (input p t) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨1,fun t => ?_⟩
    obtain ⟨b,hb,out⟩ := tower_chain t
    exact ⟨b,1+t,hb,by omega,fun j hj => ⟨1+j,by omega,out j hj⟩,by simp⟩
  | @insert p A h ih =>
    obtain ⟨B,hB⟩ := ih (fun q hq => ok q (mem_insert_of_mem hq))
    have top := ok p (mem_insert_self _ _)
    obtain ⟨D,hD⟩ := eval_pos_mem id top.pos
    refine ⟨B+D,fun t => ?_⟩
    obtain ⟨b,l,hb,ll,all,prev⟩ := hB t
    have ep := top.at_tower t
    have e : Easy t D (input p t : ℤ) := by
      rw [input,Int.toNat_of_nonneg ep.le]
      exact hD t
    obtain ⟨u,n,ln,nl,hu,x,got⟩ := e.pos (by unfold input; omega) b l hb all
    refine ⟨u,n,hu,by omega,fun j hj => (all j hj).extend ln x,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|a
    · exact got
    exact (prev q a).extend ln x

lemma intervals (F : Finset ℤ[X]) (deg : ∀ f ∈ F, 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff)
    (w : ℕ) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 4 ∧
      ∀ B : ℕ, ∀ᶠ t : ℕ in atTop, t ≤ input P t ∧
        ∃ b l, Chain b l ∧ ∀ r ≤ w, l+B < length (input P t+r) ∧
          ∀ f ∈ F, ∃ i ≤ l, (b i : ℤ) = f.eval (input P t+r : ℤ) := by
  classical
  let G := fun r : ℕ => fun f : ℤ[X] => f.comp (X+C (r:ℤ))
  have ok : ∀ᶠ h : ℕ in atTop, ∀ r ∈ range (w+1), ∀ f ∈ F,
      Thick ((G r f).comp (Q.scaleRoots (h:ℤ))) := by
    refine (eventually_all_finset _).mpr fun r _ =>
      (eventually_all_finset _).mpr fun f hf => ?_
    apply eventually_thick
    · simpa only [G,natDegree_comp,natDegree_X_add_C,mul_one] using (deg _ hf).1
    rw [show (G r f) = _ from rfl,leadingCoeff_comp (by rw [natDegree_X_add_C]; decide : (X+C (r:ℤ)).natDegree ≠ 0),
        (monic_X_add_C _).leadingCoeff,one_pow,mul_one]
    exact (deg f hf).2
  obtain ⟨h,hh,hpos⟩ := (ok.and (eventually_gt_atTop 0)).exists
  let P := Q.scaleRoots (h:ℤ)
  have dp : P.natDegree = 4 := by rw [show P = _ from rfl,natDegree_scaleRoots,q4.2.1]
  have mp : P.Monic := (monic_scaleRoots_iff _).mpr q4.1
  let A := (range (w+1)).biUnion fun r => F.image fun f => (G r f).comp P
  have good : ∀ p ∈ A, Thick p := by
    intro p hp
    obtain ⟨r,hr,mem⟩ := mem_biUnion.mp hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp mem
    exact hh r hr f hf
  obtain ⟨D,hD⟩ := finite_append A good
  refine ⟨P,mp,dp,fun B => ?_⟩
  have fail : ∀ᶠ t : ℕ in atTop, ∀ r ∈ range (w+1),
      t+(D+B) < length (input (P+C (r:ℤ)) t) := by
    refine (eventually_all_finset _).mpr fun r _ => ?_
    apply reject (mp.add_of_left (degree_lt_degree (by rw [natDegree_C,dp]; decide)))
      (by rw [natDegree_add_C,dp]; decide)
    intro e
    have bad := e 2
    rw [coeff_add,coeff_C,ite_eq_right (by decide),add_zero] at bad
    unfold P at bad
    rw [coeff_scaleRoots,q4.2.2,q4.2.1,neg_one_mul] at bad
    exact not_lt.mpr bad (neg_neg_of_pos (by positivity))
  filter_upwards [fail,poly_bounds mp (by omega)] with t ht ht'
  have large : t ≤ input P t := by
    have big := tower_big t
    have := Nat.pow_le_pow_right (by omega : 0 < tower t) (show 2 ≤ P.natDegree by omega)
    have hl := ht'.2.1
    have mul := Nat.mul_le_mul_right (tower t) big
    rw [sq] at this
    exact (tower_strict.id_le t).trans (Nat.le_of_mul_le_mul_left ((mul.trans this).trans hl) (by decide))
  obtain ⟨b,l,hb,hl,_,out⟩ := hD t
  refine ⟨large,b,l,hb,fun r hr => ⟨?_,?_⟩⟩
  · have hg := ht r (mem_range.mpr (by omega))
    rw [show input (P+C (r:ℤ)) t = input P t+r by
      unfold input
      rw [eval_add,eval_C]; have := ht'.1; omega] at hg
    omega
  intro f hf
  have mem : (G r f).comp P ∈ A :=
    mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),mem_image_of_mem _ hf⟩
  obtain ⟨i,hi,ei⟩ := out _ mem
  refine ⟨i,hi,?_⟩
  rw [ei,input,Int.toNat_of_nonneg ((good _ mem).at_tower t).le]
  simp only [G,eval_comp,eval_add,eval_X,eval_C,input,Int.toNat_of_nonneg ht'.1.le]

end PolyPowers
