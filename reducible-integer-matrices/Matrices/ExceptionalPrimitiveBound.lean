module

public import Matrices.ExceptionalShortProfile

@[expose] public section

namespace Matrices
open Polynomial Finset Module NumberField MulAction Real
attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

def ExceptionalPrimitiveCase (f : ℚ[X]) : Prop :=
  ∃ _hf : Fact (Irreducible f), IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
    (AdjoinRoot f →ₐ[ℚ] f.SplittingField)

noncomputable def exceptionalRootRadius (n : ℕ) : ℝ :=
  n * (2 * max 1 (n : ℝ)) ^ n + 1

theorem exceptionalRootRadius_one (n : ℕ) : 1 ≤ exceptionalRootRadius n := by
  unfold exceptionalRootRadius; exact le_add_of_nonneg_left (by positivity)

theorem exceptional_original {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (ht : 1 ≤ T)
    {f : ℚ[X]} [hf : Fact (Irreducible f)] (h : f ∈ exceptionalPolynomials n T) :
    f.Monic ∧ f.natDegree = n ∧ finrank ℚ f.SplittingField < n.factorial ∧
    IsIntegral ℤ (AdjoinRoot.root f) ∧ (∀ z : ℤ, AdjoinRoot.root f ≠ z) ∧
    house (AdjoinRoot.root f) ≤ exceptionalRootRadius n * T := by
  classical
  obtain ⟨hp,_,hb⟩ := mem_filter.mp h
  obtain ⟨P,hP,he⟩ := mem_image.mp hp
  obtain ⟨hm,hd,hc⟩ := (Set.Finite.mem_toFinset _).mp hP
  change P.map (algebraMap ℤ ℚ) = f at he
  have hm' : f.Monic := he ▸ hm.map _
  have hd' : f.natDegree = n := by rw [← he,hm.natDegree_map,hd]
  have hi : IsIntegral ℤ (AdjoinRoot.root f) := by
    refine ⟨P,hm,?_⟩
    erw [← Polynomial.aeval_def,← aeval_map_algebraMap ℚ,he,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  refine ⟨hm',hd',exceptional_proper_order hd' P he hb,hi,?_,?_⟩
  · intro z hz
    have hh : minpoly ℚ (AdjoinRoot.root f) = f :=
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hm'
    rw [hz,←map_intCast (algebraMap ℚ (AdjoinRoot f)),minpoly.eq_X_sub_C] at hh
    have hv := congrArg natDegree hh
    rw [natDegree_X_sub_C,hd'] at hv
    omega
  apply exceptional_house_iff.mpr
  intro φ
  have hh : (P.map (Int.castRingHom ℂ)).eval (φ (AdjoinRoot.root f)) = 0 := by
    have he' : aeval (AdjoinRoot.root f) P = 0 := by
      erw [← aeval_map_algebraMap ℚ,he,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
    change (P.map (algebraMap ℤ ℂ)).eval (φ.toIntAlgHom (AdjoinRoot.root f)) = 0
    erw [eval_map,← aeval_def,aeval_algHom_apply,he',map_zero]
  unfold exceptionalRootRadius; refine exceptional_root_size _ ((hm.natDegree_map _).trans hd) ?_ (by positivity) ht ?_ hh
  · rw [← hd,coeff_map,hm.coeff_natDegree,map_one,norm_one]
  · intro i _
    rw [coeff_map,Int.coe_castRingHom, Complex.norm_intCast]
    exact hc i

end Matrices

namespace Matrices
open Polynomial Finset Module NumberField MulAction Real
attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

def ExceptionalSelected (n : ℕ) (R : ℝ) (f : ℚ[X]) (P : ℤ[X]) (w : ℝ) : Prop :=
  1 ≤ w ∧ w ≤ R ∧ ∀ r : ℝ, 1 ≤ r → r ≤ w → w ≤ 2*r →
    ExceptionalLift n R r (P.map (algebraMap ℤ ℚ)) f ∧
    ExceptionalCentered n (2^n) (2*r) P ∧
    ∃ D, ExceptionalPrimitive n D (verticalBase P) (P.coeff 0) ∧
      (exceptionalCutoff n / 2^(n-1))*(2*r)^(n-1) ≤ √D

theorem exceptional_select {n : ℕ} (hn : 5 ≤ n) {T : ℝ} (ht : 1 ≤ T)
    {f : ℚ[X]} (h : f ∈ exceptionalPolynomials n T) (hp : ExceptionalPrimitiveCase f) :
    ∃ P : ℤ[X], ∃ w : ℝ, ExceptionalSelected n ((2*n*exceptionalRootRadius n)*T) f P w := by
  obtain ⟨hf,hp⟩ := hp
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hm,hd,hu,hi,hz,hb⟩ := exceptional_original hn2 ht h
  have hdeg := (exceptional_root_degree f).trans hd
  obtain ⟨x,hx,hx'⟩ := exceptional_shortest hi hz
  have hi' : IsGalois ℚ f.SplittingField := {}
  obtain ⟨_,⟨e⟩⟩ := exceptional_generator_equiv hx (exceptional_embedding_card f) hp
  refine ⟨minpoly ℤ x,house x,one_le_house_of_isIntegral hx.integral hx.nonzero,?_,?_⟩
  · rw [hdeg] at hx'
    rw [mul_assoc]
    exact hx'.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  intro r hr hl hh
  refine ⟨?_,exceptional_short_profile hn hm hd hu hp hx hr hl hh⟩
  have hu' : house (AdjoinRoot.root f) ≤ (2*n*exceptionalRootRadius n)*T := by
    rw [mul_assoc]
    exact hb.trans (le_mul_of_one_le_left ((house_nonneg _).trans hb) (by
      have hv : 2 ≤ (n:ℝ) := by exact_mod_cast hn2
      linarith))
  have ht' := exceptional_lift hdeg hx e hi hu' hl
  have he : minpoly ℚ (AdjoinRoot.root f) = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic hm
  erw [he] at ht'; exact ht'

end Matrices

namespace Matrices
open Polynomial Finset Real

theorem exceptional_shell_numeric {n : ℕ} {R r B d : ℝ} (hb : 0 < B)
    (hr : 1 ≤ r) (hu : r ≤ R) :
    B * (2*r)^d * ((2*(n*R)+2)*(1+2*R/r)^n) ≤
      (B * 2^d * (2*n+2) * 3^n * R^(n+1)) * r^(d-n) := by
  have hr0 : 0 < r := by linarith
  have hR : 0 < R := by linarith
  have h1 : 2*(n*R)+2 ≤ (2*n+2)*R := by linarith
  have h2 : 1+2*R/r ≤ 3*R/r := by
    rw [← le_sub_iff_add_le,←sub_div, le_div_iff₀ hr0]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 n) (by positivity) (by positivity))
      (by positivity : 0 ≤ B * (2*r)^d)) ?_
  rw [Real.mul_rpow (by norm_num) hr0.le,Real.rpow_sub hr0,Real.rpow_natCast,
    div_pow,mul_pow,pow_succ R]
  exact le_of_eq (by ring)

theorem exceptional_select_count {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ S : Finset ℚ[X],
      (∀ f ∈ S, ∃ P : ℤ[X], ∃ w : ℝ, ExceptionalSelected n R f P w) →
      (S.card:ℝ) ≤ B * R^((n:ℝ)*(n-1)/2+1/2+ε) := by
  classical
  have hδ := div_pos (exceptionalCutoff_pos (by omega : 2 ≤ n))
    (by positivity : (0:ℝ) < 2^(n-1))
  obtain ⟨B,hb,hc⟩ := exceptional_centered_box hn (by positivity : (0:ℝ) ≤ 2^n) he hδ
  let d := (n:ℝ)*(n-1)/2-1/2+ε
  let C := B*2^d*(2*n+2)*3^n
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*C,by positivity,?_⟩
  intro R hR S h
  have hR0 : 0 < R := by linarith
  choose! P w hw using h
  have hd : 1 ≤ d-n := by
    have hh : 5 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold d
    nlinarith
  have hu := exceptional_dyadic w S hd (by positivity : 0 ≤ C*R^(n+1))
    (fun f hf => (hw f hf).1) (R := R)
  have heq : 2*(C*R^(n+1))*R^(d-n) = 2*C*R^((n:ℝ)*(n-1)/2+1/2+ε) := by
    rw [← mul_assoc,mul_assoc (2*C),← Real.rpow_natCast R (n+1), ← Real.rpow_add hR0]
    push_cast
    unfold d
    congr 2
    ring
  rw [←heq]
  refine hu ?_ hR (fun f hf => (hw f hf).2.1)
  intro r hr hr' A ha hh
  have hr0 : 0 < r := by linarith
  have hA (f) (hf : f ∈ A) := (hw f (ha hf)).2.2 r hr (hh f hf).1 (hh f hf).2
  have hp := hc (by linarith : 2 ≤ 2*r) (A.image P)
    (by intro Q hQ; obtain ⟨f,hf,rfl⟩ := mem_image.mp hQ; exact (hA f hf).2.1)
    (by intro Q hQ; obtain ⟨f,hf,rfl⟩ := mem_image.mp hQ; exact (hA f hf).2.2)
  have hl := exceptional_fibres A P (fun Q _ => exceptional_pack_lifts (n := n) hR0.le hr0
    (P := Q) _ (by intro f hf;obtain ⟨hf,hq⟩ := mem_filter.mp hf;rw [←hq];exact (hA f hf).1))
  exact hl.trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans
    (exceptional_shell_numeric hb hr hr'))

end Matrices

namespace Matrices
open Polynomial Finset Real

theorem exceptional_primitive_bound {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ S : Finset ℚ[X],
      S ⊆ exceptionalPolynomials n T → (∀ f ∈ S, ExceptionalPrimitiveCase f) →
      (S.card:ℝ) ≤ B * T^((n:ℝ)*(n-1)/2+1/2+ε) := by
  obtain ⟨B,hb,hc⟩ := exceptional_select_count hn he
  let L : ℝ := 2*n*exceptionalRootRadius n
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by linarith) (exceptionalRootRadius_one n)
  have hl' : 0 < L := by linarith
  refine ⟨B * L^((n:ℝ)*(n-1)/2+1/2+ε),by positivity,?_⟩
  intro T ht S hs hh
  have ht' : 1 ≤ T := by linarith
  have hv := hc (one_le_mul_of_one_le_of_one_le hl ht') S
    (fun f hf => exceptional_select hn ht' (hs hf) (hh f hf))
  rwa [Real.mul_rpow hl'.le (by linarith : 0 ≤ T),←mul_assoc] at hv

end Matrices
