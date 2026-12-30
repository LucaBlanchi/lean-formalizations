module
public import Proofs.SizeUpper

@[expose] public section
noncomputable section
namespace RadicalPC
open MvPolynomial Finset

/-- Linear combinations of bounded products of one input with an arbitrary multiplier.
The additive degree constraint is exact for nonzero products over a field. -/
def staticSpace {σ K : Type} [Field K] (F : Set (MvPolynomial σ K)) (D : ℕ) :=
  Submodule.span K {P | ∃ f ∈ F, ∃ Q : MvPolynomial σ K,
    Q.totalDegree + f.totalDegree ≤ D ∧ P = Q * f}

namespace Static
variable {K : Type} [Field K] {m l D : ℕ}


theorem upper (hD : m+1 ≤ D) : 1 ∈ staticSpace (family K (Fin m) (Fin l) Unit) D := by
  let S := blockSum K (Fin l) Unit (M := Fin m)
  let W := staticSpace (family K (Fin m) (Fin l) Unit) D
  have ds (i : Fin m) : (S i).totalDegree ≤ 1 := by
    simpa [S] using (block_bound (K := K) (J := Fin l) (T := Unit) i)
  have dp (s : Finset (Fin m)) : (∏ i ∈ s, S i).totalDegree ≤ s.card := by
    apply (totalDegree_finsetProd ..).trans
    simpa using sum_le_sum (s := s) (fun i _ => ds i)
  have all (s : Finset (Fin m)) : (∏ i ∈ s, S i) ∈ W := by
    refine strongDownwardInduction (p := fun s => (∏ i ∈ s, S i) ∈ W) (n := m) ?_ s
      (by simpa using card_le_univ s)
    intro t ih ht
    let P := ∏ j ∈ t, S j
    have e : P * ((∑ i, S i) - 1) ∈ W := by
      apply Submodule.subset_span
      refine ⟨_,.inr (.inr rfl),P,?_,rfl⟩
      have hb : ((∑ i, S i) - 1).totalDegree ≤ 1 :=
        (totalDegree_sub ..).trans (max_le (totalDegree_finsetSum_le fun i _ => ds i) (by simp))
      exact (Nat.add_le_add (dp t) hb).trans (by omega)
    have u : (∑ i, P * S i) ∈ W := by
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i ∈ t
      · apply Submodule.subset_span
        refine ⟨_,.inr (.inl ⟨i,rfl⟩),∏ j ∈ t.erase i, S j,?_,?_⟩
        · change _ + (S i ^ 2).totalDegree ≤ D
          rw [deg_square]
          have he := dp (t.erase i)
          have hc := card_erase_add_one hi
          have hd := ds i
          omega
        · change P * S i = _ * (S i ^ 2)
          unfold P
          rw [← mul_prod_erase t S hi]
          ring
      · have hh := ih (t₂ := insert i t) (by simpa using card_le_univ (insert i t))
          (ssubset_insert hi)
        rwa [prod_insert hi,mul_comm] at hh
    simpa only [← mul_sum,mul_sub,mul_one,sub_sub_cancel,P]
      using W.sub_mem u e
  simpa using all ∅

theorem impossible [CharZero K] : ¬ Good m (base (Fin m) K) := by
  rintro ⟨q,hq,e⟩
  have he (s : Finset (Fin m)) : q s = -(s.card.factorial : K) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have h := congrFun e s
      by_cases z : s = ∅
      · subst s; simpa [up,base] using congrArg Neg.neg h
      rw [Pi.sub_apply,base,ite_eq_right z,sub_eq_zero] at h
      rw [← h,up]
      have f : ∀ i ∈ s, q (s.erase i) = -((s.card-1).factorial : K) := by
        intro i hi
        rw [ih _ (erase_ssubset hi),card_erase_of_mem hi]
      rw [sum_congr rfl f,sum_const,nsmul_eq_mul,mul_neg]
      have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
      have hh := Nat.factorial_succ (s.card-1)
      rw [Nat.sub_add_cancel hc] at hh
      rw [← Nat.cast_mul,← hh]
  have h := he univ
  rw [hq _ (by simp)] at h
  exact ((Nat.cast_ne_zero (R := K)).mpr (Nat.factorial_pos _).ne') (neg_eq_zero.mp h.symm)

theorem bool_zero (p : Fin m → Pair (Fin l) Unit K)
    (Q : MvPolynomial (Fin m × Fin l × Unit) K) (i : Fin m × Fin l × Unit) :
    proj p (Q * (X i ^ 2 - X i)) = 0 := by
  rw [Q.as_sum,sum_mul,map_sum]
  apply sum_eq_zero
  intro e _
  rw [mul_sub,sq,← mul_assoc,map_sub]
  change proj p (monomial e _ * monomial (Finsupp.single i 1) 1 * monomial (Finsupp.single i 1) 1) -
      proj p (monomial e _ * monomial (Finsupp.single i 1) 1) = 0
  simp only [monomial_mul_monomial,proj_mono,mul_one,support_plus,union_assoc,
    union_idempotent,sub_self]

theorem relation_degree [CharZero K] (hm : 2 ≤ m) (hl : 1 ≤ l) :
    1 ≤ ((∑ i : Fin m, blockSum K (Fin l) Unit i) - 1).totalDegree := by
  let a := fun _ : Fin m => (0 : K)
  let Y : MvPolynomial (Fin m) K := (∑ i : Fin m, X i) - 1
  have hh : 1 ≤ Y.totalDegree := by
    by_contra! h
    have e := totalDegree_eq_zero_iff_eq_C.mp (show Y.totalDegree = 0 by omega)
    have h1 := congrArg (eval (fun _ => (1 : K))) e
    simp [Y,map_sum] at h1
    omega
  have he := Substitution.exact_degree (T := Unit) a (⟨0,hl⟩ : Fin l) (by simp) Y
  simp [a,Y,map_sum,Substitution.subst_X] at he
  rw [he]; exact hh

theorem lower [CharZero K] (hm : 2 ≤ m) (hl : 2*m-1 ≤ l)
    (hd : D ≤ m) : 1 ∉ staticSpace (family K (Fin m) (Fin l) Unit) D := by
  have room : Room K (Fin l) Unit m := by
    refine ⟨by simp,by simpa using (show 1 ≤ m by omega),by simp [Long]; omega,?_⟩
    exact fun n hn _ => Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨p,hp,e⟩ := canonical room
  let f := fun _ : Fin m => p
  have hf : ∀ i, Valid m 0 (f i) := fun _ => hp
  have aux (P : MvPolynomial (Fin m × Fin l × Unit) K)
      (h : P ∈ staticSpace (family K (Fin m) (Fin l) Unit) D) :
      Good m (proj f P) := by
    induction h using Submodule.span_induction with
    | zero => rw [map_zero]; exact good_zero
    | add _ _ _ _ u v => rw [map_add]; exact u.add v
    | smul a _ _ u => rw [map_smul]; exact u.smul a
    | mem P h =>
      obtain ⟨g,hg,Q,hQ,rfl⟩ := h
      rcases hg with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
      · rw [bool_zero]; exact good_zero
      · rw [deg_square] at hQ
        have hdg := Substitution.exact_degree (T := Unit) (fun _ : Fin m => (0:K))
          (⟨0,by omega⟩ : Fin l) (by simp) (X i)
        simp [Substitution.subst_X] at hdg
        have h1 := proj_block f hf i Q (by simp; omega)
        have h2 := proj_block f hf i (Q * blockSum K (Fin l) Unit i) (by
          simp only [Fintype.card_unit]
          apply (Nat.add_le_add_right (totalDegree_mul ..) 1).trans
          omega)
        rw [sq,← mul_assoc,h2,h1,shift_twice]
        exact good_zero
      · have d := relation_degree (K := K) (l := l) hm (by omega)
        have h1 := proj_below f room.pos (i := ⟨0,by omega⟩) hf (by simpa [f] using hp) Q (by omega)
        refine ⟨proj f Q,by simpa using h1,?_⟩
        rw [mul_sub,mul_one,mul_sum,map_sub,map_sum,← sum_shift]
        congr 1
        exact sum_congr rfl fun i _ => (proj_block f hf i Q (by simp; omega)).symm
  intro h
  have h1 := aux 1 h
  rw [proj_one _ room.pos hf] at h1
  exact impossible (by simpa [f,e] using h1)

end Static
end RadicalPC
