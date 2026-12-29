module

public import Proofs.Inverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Primitive nonconstant part, denominator descent and the converse test. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {F G : ℤ[X]} {A B D : ℚ[X]}

/-- Equivalently, the gcd of the nonconstant coefficients is one. -/
def PrimitivePart (G : ℤ[X]) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ j : ℕ, 0 < j ∧ ¬(p:ℤ) ∣ G.coeff j

lemma primitive_descent (pri : PrimitivePart G)
    (h : ∃ U : ℚ[X], ratPoly F = U.comp (ratPoly G)) :
    ∃ H : ℤ[X], F = H.comp G := by
  classical
  obtain ⟨U,hu⟩ := h
  obtain ⟨D,d,P,hp⟩ := common_denom U
  have clear : ∃ d : ℕ, 0 < d ∧ ∃ P : ℤ[X], P.comp G = C (d:ℤ)*F := by
    refine ⟨D,d,P,rat_inj ?_⟩
    rw [show ratPoly (P.comp G) = _ from map_comp (Int.castRingHom ℚ) P G,
      show ratPoly (C (D:ℤ)*F) = _ from Polynomial.map_mul (Int.castRingHom ℚ)]
    change (ratPoly P).comp (ratPoly G) = _ * ratPoly F
    simp only [hp,hu,C_mul_comp,map_C,Int.coe_castRingHom,Int.cast_natCast]
  let n := Nat.find clear
  obtain ⟨hn,Q,hQ⟩ := Nat.find_spec clear
  change 0 < n at hn
  change Q.comp G = C (n:ℤ)*F at hQ
  by_cases en : n = 1
  · rw [en] at hQ
    exact ⟨Q,by simpa using hQ.symm⟩
  obtain ⟨p,hp',m,em⟩ := Nat.exists_prime_and_dvd en
  let : Fact p.Prime := ⟨hp'⟩
  let φ := Int.castRingHom (ZMod p)
  have z : (Q.map φ).comp (G.map φ) = 0 := by
    rw [← map_comp,hQ,Polynomial.map_mul,map_C]
    have hn' : φ (n:ℤ) = 0 := by
      simp only [φ,Int.coe_castRingHom,Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨m,em⟩
    rw [hn',map_zero,zero_mul]
  have zq : Q.map φ = 0 := by
    rcases comp_eq_zero_iff.mp z with h|⟨_,h⟩
    · exact h
    obtain ⟨j,hj,bad⟩ := pri p hp'
    exfalso
    apply bad
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change φ (G.coeff j) = 0
    rw [←coeff_map,h,coeff_C,ite_eq_right hj.ne']
  have dvd : C (p:ℤ) ∣ Q := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change φ (Q.coeff i) = 0
    rw [←coeff_map,zq,coeff_zero]
  obtain ⟨V,hV⟩ := dvd
  rw [hV,C_mul_comp,em,Nat.cast_mul,map_mul,mul_assoc] at hQ
  have pv : 0 < m := Nat.pos_of_mul_pos_left (em ▸ hn : 0 < p*m)
  have less : m < n := by rw [em];exact lt_mul_of_one_lt_left pv hp'.one_lt
  exact False.elim (less.not_ge (Nat.find_min' clear ⟨pv,V,
    mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast hp'.ne_zero : (p:ℤ) ≠ 0)) hQ⟩))

lemma comp_dvd (U : ℚ[X]) (h : D ∣ A-B) : D ∣ U.comp A-U.comp B := by
  rw [comp_eq_sum_left,comp_eq_sum_left,Polynomial.sum,Polynomial.sum,←sum_sub_distrib]
  exact dvd_sum fun i _ => by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow A B i)) _

lemma initial_exists (hg : Growth G) (pos : Pos G) : ∃ e, Initial G e := by
  classical
  have h : ∃ j : ℕ, 0 < j ∧ 0 < G.coeff j := ⟨_,hg⟩
  obtain ⟨e,he⟩ := Nat.find_spec h
  exact ⟨_,pos,e,he,fun i hi lt =>
    le_antisymm (le_of_not_gt (fun hp => lt.not_ge (Nat.find_min' h ⟨hi,hp⟩))) (pos _)⟩

lemma positive_outer {H : ℤ[X]} (hg : Growth G) (pos : Pos G) (z : G.coeff 0 = 0)
    (test : Substitution (H.comp G) G) : Pos H := by
  obtain ⟨e,ini⟩ := initial_exists hg pos
  intro i
  obtain ⟨Q,_,dv,hp⟩ := inverse_test ini test (i*e)
  have pass := hp _ le_rfl
  change 0 ≤ (((H.comp G).map _).comp _).coeff _ at pass
  rw [map_comp,comp_assoc] at pass
  have keep := X_pow_dvd_iff.mp (comp_dvd (ratPoly H) dv) (i*e) (by have := ini.2.1;omega)
  rw [coeff_sub] at keep
  change 0 ≤ ((ratPoly H).comp ((ratPoly G).comp (Q*X))).coeff _ at pass
  rw [sub_eq_zero.mp keep,headForm,z,Int.cast_zero,map_zero,zero_add,
    show C (G.coeff e:ℚ)*X^e = (C (G.coeff e:ℚ)*X).comp (X^e) by rw [C_mul_comp,X_comp],
    ←comp_assoc,←expand_eq_comp_X_pow,coeff_expand_mul ini.2.1,rat_dilated,rat_coeff] at pass
  have p : 0 < (G.coeff e:ℚ) := by exact_mod_cast ini.2.2.1
  exact_mod_cast (mul_nonneg_iff_of_pos_right (pow_pos p i)).mp pass

lemma easy_outer {H : ℤ[X]} (hf : Growth F) (hg : Growth G) (eq : F = H.comp G)
    (pos : Pos H) : Cheaper F G := by
  have nz : 0 < H.natDegree := by
    have := hf.1
    rw [eq,natDegree_comp] at this
    exact Nat.pos_of_mul_pos_right this
  have lead : 0 < H.leadingCoeff := lt_of_le_of_ne (pos _) (Ne.symm (leadingCoeff_ne_zero.mpr
    (by intro h;rw [h,natDegree_zero] at nz;omega)))
  obtain ⟨B,hB⟩ := horner lead pos
  refine ⟨B,?_⟩
  filter_upwards [grow_input hg.1 hg.2 0] with n hn
  simp only [Nat.cast_zero] at hn
  obtain ⟨x,xe,a,ha,⟨i,hi,ex⟩,_⟩ := hB (G.eval (n:ℤ)).toNat (by omega)
  rw [Int.toNat_of_nonneg hn.le] at xe
  rw [eq,eval_comp,←xe,Int.toNat_natCast]
  exact (Reaches.le ⟨a,ha.take hi,ex⟩).trans hi

end PolyPowers
