module
public import Proofs.KassabovPak
public import Proofs.Splice

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Real

theorem sym_kesten (h : ∀ i, ∃ j, S i * S j = 1) {b : ℝ} (hb : Super S b) (hd : 2 ≤ Fintype.card I) :
    tree (Fintype.card I) ≤ b := by
  obtain ⟨f,pf,hf⟩ := hb
  let A := {a | ∃ g i, a = f (g * S i) / f g}
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have ha : A.Nonempty := ⟨_,1,i,rfl⟩
  have hn : (0:ℝ) ∈ lowerBounds A := by
    rintro _ ⟨g,i,rfl⟩
    exact (div_pos (pf _) (pf _)).le
  let r := sInf A
  let D := (Fintype.card I:ℝ) - 1
  have lb (g : G) (i : I) : r * f g ≤ f (g * S i) :=
    (le_div_iff₀ (pf _)).mp (csInf_le ⟨0,hn⟩ (show f (g*S i) / f g ∈ A from ⟨g,i,rfl⟩))
  have hi (g : G) (i : I) : f (g * S i) ≤ (b-D*r)*f g := by
    have hh := Finset.single_le_sum (f := fun j => f (g*S j) - r*f g)
      (fun j (_ : j ∈ Finset.univ) => sub_nonneg.mpr (lb g j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    unfold D
    have e := hf g
    unfold adj at e
    linarith
  have hi' (g : G) (i : I) : f g ≤ (b-D*r)*f (g * S i) := by
    obtain ⟨j,hj⟩ := h i
    simpa [mul_assoc,hj] using hi (g*S i) j
  have hd' : 0 < b-D*r := pos_of_mul_pos_left ((pf _).trans_le (hi 1 i)) (pf _).le
  have he : 1/(b-D*r) ≤ r := by
    apply le_csInf ha
    rintro _ ⟨g,i,rfl⟩
    rw [div_le_div_iff₀ hd' (pf _),one_mul,mul_comm _ (b-D*r)]
    exact hi' g i
  have hr := lt_of_lt_of_le (div_pos zero_lt_one hd') he
  have dp : 0 ≤ D := by unfold D; have : (2:ℝ) ≤ Fintype.card I := (by exact_mod_cast hd);linarith
  change 2*√D ≤ b
  apply le_of_mul_le_mul_right _ hr
  have e : (√D*r)^2 = D*r^2 := by rw [mul_pow,sq_sqrt dp]
  nlinarith [(div_le_iff₀ hd').mp he,sq_nonneg (√D*r-1)]

theorem kesten (h : Mark S) {b : ℝ} (hb : Super S b) (hd : 2 ≤ Fintype.card I) :
    tree (Fintype.card I) ≤ b := sym_kesten h.sym.rev hb hd

theorem boundsY (d : ℕ) (hd : 2 ≤ d) : Y d ⊆ Icc (tree d) d := by
  rintro x ⟨G,I,_,_,S,rfl,h,ht,_⟩
  exact ⟨le_of_forall_gt_imp_ge_of_dense fun _ hb => kesten h (super_of_bound h ht.1 hb) hd,
    ht.2 ⟨Nat.cast_nonneg _,fun n => steps_bound _ n _⟩⟩

theorem tree_Y (d : ℕ) (hd : 2 ≤ d) : tree d ∈ Y d := by
  by_cases e : d = 2
  · subst d
    exact ⟨_,_,_,_,_,by simp,line_mark,by norm_num [tree];exact line_top line_mark,inferInstance⟩
  obtain ⟨G,I,_,_,S,hI,hm,ht,hG⟩ := single
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have hsub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have su (f : G → ℝ) (g : G) : adj S f g = f (g * S i) := by
    rw [adj,Fintype.sum_eq_single i]
    exact fun j h => (h (Subsingleton.elim _ _)).elim
  have dd : 2 < (d:ℝ) := by exact_mod_cast (by omega : 2 < d)
  let t := (√((d:ℝ)-1))⁻¹
  have hi : 1 < √((d:ℝ)-1) := by rw [Real.lt_sqrt (by norm_num)];linarith
  have hp : 0 < t := by unfold t; positivity
  have hl : 1*t < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hi
  have : NeZero d := ⟨by omega⟩
  have hh := free_upper hm ht.1 hp hl d
  have h0 := res_eq hm ht.1 hp hl 1
  have h1 := res_eq hm ht.1 hp hl (S i)
  rw [su,mass,ite_eq_left rfl,one_mul] at h0
  rw [su,mass,ite_eq_right (hm.nontriv _),hm.square,zero_add] at h1
  have ef : res S t (S i) = t * res S t 1 := by rw [← h1,mul_inv_cancel_left₀ hp.ne']
  rw [ef] at h0
  have er : (res S t 1)⁻¹ = t⁻¹-t := by
    apply inv_eq_of_mul_eq_one_left
    linarith
  have et : (d:ℝ)/t - (d-1:ℝ) / res S t 1 = tree d := by
    rw [div_eq_mul_inv,div_eq_mul_inv,er]
    unfold tree t
    rw [inv_inv]
    have aux : ((d:ℝ)-1) * (√((d:ℝ)-1))⁻¹ = √((d:ℝ)-1) := by
      exact (mul_inv_eq_iff_eq_mul₀ (by linarith)).mpr (Real.mul_self_sqrt (by linarith)).symm
    linarith
  rw [et] at hh
  have ec : Fintype.card (Fin d × I) = d := by simp [hI]
  refine ⟨_,_,_,_,copies d S,ec,copies_mark hm d,top_of_super (copies_mark hm _) hh ?_,free_rf⟩
  intro b hb
  rw [← ec]
  exact kesten (copies_mark hm d) hb (by rw [ec];exact hd)

end
end SpectralRadii.Walk
