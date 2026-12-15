module

public import Matrices.ExceptionalIntermediate

@[expose] public section

namespace Matrices
open Polynomial Finset Module NumberField IntermediateField

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

def ExceptionalThetaWeight (d m : ℕ) (R : ℝ) (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.natDegree = d ∧
  ∀ j, |(P.coeff j:ℝ)| ≤ 2^d * (exceptionalThetaConstant d m * R^m)^(d-j)

def ExceptionalTowerLift (d m c : ℕ) (R : ℝ) (q : ℚ[X]) (f : ℚ[X]) : Prop :=
  ∃ _hq : Fact (Irreducible q), let F := AdjoinRoot q
  finrank ℚ F = d ∧
  ∃ b : F[X], b.Monic ∧ b.natDegree = m ∧ b.eval (c:F) = AdjoinRoot.root q ∧
    b ∣ f.map (algebraMap ℚ F) ∧
    ∀ j, IsIntegral ℤ (b.coeff j) ∧ house (b.coeff j) ≤ 2^m * R^(m-j)

theorem exceptional_tower_lift {F : Type*} [Field F] [NumberField F]
    {f : ℚ[X]} {p : F[X]} (hm : p.Monic) (hdiv : p ∣ f.map (algebraMap ℚ F))
    {d m c : ℕ} (hF : finrank ℚ F = d) (hd : p.natDegree = m) (hc : c ≤ d^2*m)
    {R : ℝ} (hr : 1 ≤ R)
    (hi : ∀ j, IsIntegral ℤ (p.coeff j) ∧ house (p.coeff j) ≤ 2^m*R^(m-j))
    (hg : ℚ⟮p.eval (c:F)⟯ = ⊤) :
    ∃ P : ℤ[X], ExceptionalThetaWeight d m R P ∧
      ExceptionalTowerLift d m c R (P.map (algebraMap ℤ ℚ)) f := by
  let x := p.eval (c:F)
  let q := minpoly ℚ x
  have hx : IsIntegral ℚ x := .of_finite ℚ x
  have hq : Fact (Irreducible q) := ⟨minpoly.irreducible hx⟩
  let e : AdjoinRoot q ≃ₐ[ℚ] F := (adjoinRootEquivAdjoin ℚ hx).trans
    ((equivOfEq hg).trans topEquiv)
  have he : e (AdjoinRoot.root q) = x := by
    unfold e
    erw [AlgEquiv.trans_apply,adjoinRootEquivAdjoin_apply_root]
    rfl
  have hR : 0 < R := by linarith
  obtain ⟨ha,hb⟩ := exceptional_theta_bound hd hc hr hi
  have hdeg : finrank ℚ (AdjoinRoot q) = d := e.toLinearEquiv.finrank_eq.trans hF
  have hp : (minpoly ℤ x).natDegree = d := by
    rw [← (minpoly.monic ha).natDegree_map (algebraMap ℤ ℚ),exceptional_minpoly_int ha]
    exact (exceptional_root_degree q).symm.trans hdeg
  refine ⟨minpoly ℤ x,⟨minpoly.monic ha,hp,?_⟩,?_⟩
  · intro j
    have hh := exceptional_vieta (by unfold exceptionalThetaConstant;positivity) hb ha e j
    exact hp ▸ hh
  rw [exceptional_minpoly_int ha]
  let i := e.symm.toRingEquiv.toRingHom
  refine ⟨hq,hdeg,p.map i,hm.map _,(hm.natDegree_map _).trans hd,?_,?_,?_⟩
  · have hh := eval_map_apply (p := p) i (c:F)
    rw [map_natCast] at hh
    exact hh.trans (e.symm_apply_eq.mpr he.symm)
  · have hh := Polynomial.map_dvd i hdiv
    rw [Polynomial.map_map] at hh
    have hcomp : i.comp (algebraMap ℚ F) = algebraMap ℚ (AdjoinRoot q) := RingHom.ext e.symm.commutes
    rw [hcomp] at hh
    exact hh
  · intro j
    rw [coeff_map]
    exact ⟨(hi j).1.map i.toIntAlgHom,(exceptional_house_equiv e.symm (p.coeff j)).le.trans (hi j).2⟩

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField

theorem exceptional_encode {A B : Type*} [DecidableEq B] {D l : ℕ} (S : Finset A)
    (u : A → ℕ → B) {C R : ℝ}
    (hi : ∀ a ∈ S, ∀ b ∈ S, (∀ j < D, u a j = u b j) → a = b)
    (hc : ∀ j < D, ((S.image fun a => u a j).card:ℝ) ≤ C * R^(l*(j+1))) :
    (S.card:ℝ) ≤ C^D * R^(l*((D+1)*D/2)) := by
  let V (j : Fin D) := S.image (fun a => u a j)
  let v (a : S) (j : Fin D) : ↥(V j) := ⟨u a j,mem_image_of_mem _ a.property⟩
  have hv : Function.Injective v := fun a b he => Subtype.ext (hi _ a.property _ b.property
    (fun j hj => congrArg Subtype.val (congrFun he ⟨j,hj⟩)))
  have hh := Fintype.card_le_of_injective v hv
  rw [Fintype.card_pi,Fintype.card_coe] at hh
  simp only [Fintype.card_coe] at hh
  refine le_trans (Nat.cast_le.mpr hh) ?_
  rw [Nat.cast_prod]
  refine le_trans (b := ∏ j : Fin D, C*R^(l*(j.val+1)))
    (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hc j j.isLt)) ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,←mul_sum]
  have hs : ∑ j : Fin D,(j.val+1) = (D+1)*D/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j+1)]
    simpa only [sum_range_succ' (fun j => j) D,add_zero,Nat.add_sub_cancel] using sum_range_id (D+1)
  rw [hs]

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField

noncomputable def exceptionalThetaBox (d m : ℕ) : ℝ :=
  (2*(2^d * exceptionalThetaConstant d m ^ d)+2)^d

theorem exceptional_theta_count {d m : ℕ} {R : ℝ} (hr : 1 ≤ R)
    (S : Finset ℤ[X]) (h : ∀ P ∈ S, ExceptionalThetaWeight d m R P) :
    (S.card:ℝ) ≤ exceptionalThetaBox d m * R^(m*(d*(d+1)/2)) := by
  classical
  have hr' : 0 < R := by linarith
  have hC : 1 ≤ exceptionalThetaConstant d m := by
    unfold exceptionalThetaConstant
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (by positivity)) (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hC' : 0 < exceptionalThetaConstant d m := by linarith
  rw [Nat.mul_comm d (d+1)]
  refine exceptional_encode (D := d) S (fun P j => P.coeff (d-1-j)) ?_ ?_
  · intro P hp Q hq he
    obtain ⟨hm,hd,_⟩ := h P hp
    obtain ⟨hm',hd',_⟩ := h Q hq
    apply (ext_iff_natDegree_le hd.le hd'.le).mpr
    intro i hi
    by_cases h : i = d
    · rw [h,←hd,hm.coeff_natDegree,hd,←hd',hm'.coeff_natDegree]
    simpa only [show d-1-(d-1-i) = i by omega] using he (d-1-i) (by omega)
  intro j hj
  let Y := 2^d * exceptionalThetaConstant d m ^ d
  have hy : 0 < Y := by unfold Y; positivity
  have hu : 1 ≤ R^(m*(j+1)) := one_le_pow₀ hr
  refine (exceptional_integer_count _ (R := Y*R^(m*(j+1))) (by positivity) ?_).trans ?_
  · intro a ha
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ha
    refine ((h P hp).2.2 (d-1-j)).trans ?_
    rw [show d-(d-1-j) = j+1 by omega,mul_pow,←pow_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hj) (by positivity)) (by positivity)
  change 2*(Y*R^(m*(j+1)))+2 ≤ (2*Y+2)*R^(m*(j+1))
  linarith

theorem exceptional_poly_recover {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    {p q : F[X]} (hp : p.Monic) (hq : q.Monic) (hd : p.natDegree = m) (hd' : q.natDegree = m)
    {x : F} (he : p.eval x = q.eval x)
    (hc : ∀ j < m-1,p.coeff (m-1-j) = q.coeff (m-1-j)) : p = q := by
  have hu (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) : p.coeff i = q.coeff i := by
    by_cases h : i = m
    · rw [h,←hd,hp.coeff_natDegree,hd,←hd',hq.coeff_natDegree]
    simpa only [show m-1-(m-1-i) = i by omega] using hc (m-1-i) (by omega)
  apply (ext_iff_natDegree_le hd.le hd'.le).mpr
  intro i hi
  by_cases hz : i = 0
  · rw [eval_eq_sum_range,eval_eq_sum_range,hd,hd',sum_range_succ',sum_range_succ'] at he
    have hh : ∑ j ∈ range m,p.coeff (j+1)*x^(j+1) =
        ∑ j ∈ range m,q.coeff (j+1)*x^(j+1) :=
      sum_congr rfl fun j hj => by rw [hu (j+1) (by omega) (mem_range.mp hj)]
    rw [hh] at he
    simpa [hz] using add_left_cancel he
  exact hu i (by omega) hi

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_same_factor {F : Type*} [Field F] [NumberField F]
    {f g : ℚ[X]} (hm : f.Monic) (hm' : g.Monic) (hd : f.natDegree = g.natDegree)
    (hi : Irreducible f) {p : F[X]} (hp : 0 < p.natDegree)
    (hx : p ∣ f.map (algebraMap ℚ F)) (hy : p ∣ g.map (algebraMap ℚ F)) : f = g := by
  rcases hi.isCoprime_or_dvd g with hc|hv
  · have hu := ((hc.map (Polynomial.mapRingHom (algebraMap ℚ F))).isUnit_of_dvd' hx hy)
    exact (hp.ne' (natDegree_eq_zero_of_isUnit hu)).elim
  exact (eq_of_monic_of_dvd_of_natDegree_le hm hm' hv hd.ge).symm

noncomputable def exceptionalFibreBox (d m : ℕ) : ℝ := ((1+2*2^m)^d : ℝ)^(m-1)

theorem exceptional_tower_fibre {d m c n : ℕ} (hm : 2 ≤ m)
    {R : ℝ} (hr : 1 ≤ R) {q : ℚ[X]} (S : Finset ℚ[X])
    (h : ∀ f ∈ S, f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧ ExceptionalTowerLift d m c R q f) :
    (S.card:ℝ) ≤ exceptionalFibreBox d m * R^(d*(m*(m-1)/2)) := by
  classical
  have hr' : 0 < R := by linarith
  rcases S.eq_empty_or_nonempty with h0|⟨f,hf⟩
  · rw [h0,card_empty,Nat.cast_zero]; unfold exceptionalFibreBox; positivity
  obtain ⟨hq,hd,_⟩ := (h f hf).2.2.2
  let F := AdjoinRoot q
  have hE (f) (hf : f ∈ S) : ∃ b : F[X], b.Monic ∧ b.natDegree = m ∧
      b.eval (c:F) = AdjoinRoot.root q ∧ b ∣ f.map (algebraMap ℚ F) ∧
      ∀ j, IsIntegral ℤ (b.coeff j) ∧ house (b.coeff j) ≤ 2^m * R^(m-j) := by
    obtain ⟨_,_,hb⟩ := (h f hf).2.2.2
    exact hb
  choose! b hb using hE
  let u (f : ℚ[X]) (j : ℕ) := (b f).coeff (m-1-j)
  have he : m*(m-1)/2 = (m-1+1)*(m-1)/2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [he]
  refine exceptional_encode (D := m-1) S u ?_ ?_
  · intro f hf g hg heq
    obtain ⟨hmf,hdf,hif,_⟩ := h f hf
    obtain ⟨hmg,hdg,_⟩ := h g hg
    obtain ⟨hp,hp',he',hdiv,_⟩ := hb f hf
    obtain ⟨ht,ht',he'',hdiv',_⟩ := hb g hg
    have hh := exceptional_poly_recover (by omega : 1 ≤ m) hp ht hp' ht' (he'.trans he''.symm) heq
    rw [← hh] at hdiv'
    exact exceptional_same_factor hmf hmg (hdf.trans hdg.symm) hif (by omega : 0 < (b f).natDegree) hdiv hdiv'
  intro j hj
  let V := S.image (fun f => u f j)
  have hu (z : V) : IsIntegral ℤ z.val ∧ house z.val ≤ 2^m * R^(j+1) := by
    obtain ⟨f,hf,he⟩ := mem_image.mp z.property
    rw [←he,← show m-(m-1-j) = j+1 by omega]
    exact (hb f hf).2.2.2.2 _
  have hv := exceptional_integer_pack (by positivity : 0 ≤ 2^m * R^(j+1))
    (fun z : V => z.val) (fun z => (hu z).2) (fun z => (hu z).1) Subtype.val_injective
  change finrank ℚ F = d at hd
  rw [Fintype.card_coe,hd] at hv
  refine hv.trans ?_
  rw [Nat.mul_comm d (j+1),pow_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith [one_le_pow₀ (n := j+1) hr]

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField IntermediateField

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

def ExceptionalTowerSelected (d m : ℕ) (R : ℝ) (f : ℚ[X]) : Prop :=
  ∃ c : ℕ, c ≤ d^2*m ∧ ∃ P : ℤ[X], ExceptionalThetaWeight d m R P ∧
    ExceptionalTowerLift d m c R (P.map (algebraMap ℤ ℚ)) f

theorem exceptional_tower_select {n : ℕ} (hn : 5 ≤ n) {T : ℝ} (ht : 1 ≤ T)
    {f : ℚ[X]} (h : f ∈ exceptionalPolynomials n T) (hp : ¬ExceptionalPrimitiveCase f) :
    f.Monic ∧ f.natDegree = n ∧ Irreducible f ∧
      ∃ d m : ℕ, 2 ≤ d ∧ 2 ≤ m ∧ d*m = n ∧
      ExceptionalTowerSelected d m (exceptionalRootRadius n * T) f := by
  classical
  have hf : Fact (Irreducible f) := ⟨(mem_filter.mp h).2.1⟩
  obtain ⟨hm,hd,_,hi,_,hb⟩ := exceptional_original (by omega : 2 ≤ n) ht h
  have he := (exceptional_root_degree f).trans hd
  have hL : IsGalois ℚ f.SplittingField := {}
  have hh : Nontrivial (AdjoinRoot f →ₐ[ℚ] f.SplittingField) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [exceptional_embedding_card,he];omega)
  obtain ⟨F,hd',hm'⟩ := exceptional_intermediate (K := AdjoinRoot f) (L := f.SplittingField)
    (fun h => hp ⟨hf,h⟩)
  let x := AdjoinRoot.root f
  let d := finrank ℚ F
  let m := finrank F (AdjoinRoot f)
  refine ⟨hm,hd,hf.out,d,m,hd',hm',(finrank_mul_finrank ℚ F (AdjoinRoot f)).trans he,?_⟩
  have hg : ℚ⟮x⟯ = ⊤ := adjoin_root_eq_top f
  have hg' : F⟮x⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top _ hg
  have hd'' := (Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hg'
  obtain ⟨c,hc,hc'⟩ := exceptional_grid_generator (minpoly F x) (exceptional_relative_inj hg)
  rw [hd''] at hc
  have hR := one_le_mul_of_one_le_of_one_le (exceptionalRootRadius_one n) ht
  have hv : minpoly F x ∣ f.map (algebraMap ℚ F) := by
    have hh := minpoly.dvd_map_of_isScalarTower ℚ F x
    have hq : minpoly ℚ x = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic hm
    erw [hq] at hh
    exact hh
  exact ⟨c,hc,exceptional_tower_lift (minpoly.monic (.of_finite F x)) hv rfl hd'' hc hR
    (exceptional_relative_coeff hg' (zero_le_one.trans hR) hb hi) hc'⟩

end Matrices
