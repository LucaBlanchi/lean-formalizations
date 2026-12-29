module
public import Proofs.Period
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)

abbrev Triple (p : ℕ) := ZMod p × ZMod p × ZMod p
def poly (t : Triple p) : K :=
  algebraMap (ZMod p) K t.1 + algebraMap (ZMod p) K t.2.1 * D.α +
    algebraMap (ZMod p) K t.2.2 * D.α ^ 2

theorem poly_inj (h : 3 ≤ D.B.dim) : Function.Injective D.poly := by
  let i : Fin D.B.dim := ⟨0,by omega⟩
  let j : Fin D.B.dim := ⟨1,by omega⟩
  let k : Fin D.B.dim := ⟨2,by omega⟩
  have he (t : Triple p) : D.poly t =
      t.1 • D.B.basis i + t.2.1 • D.B.basis j + t.2.2 • D.B.basis k := by
    simp [i,j,k,poly,Algebra.smul_def]
  intro x y heq
  rw [he,he] at heq
  have h1 : i ≠ j := by simp [i,j]
  have h2 : i ≠ k := by simp [i,k]
  have h3 : j ≠ k := by simp [j,k]
  apply Prod.ext
  · simpa only [map_add,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
      h1,h2,h1.symm,h2.symm,ite_true,ite_false,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
      using congrArg (D.B.basis.coord i) heq
  apply Prod.ext
  · simpa only [map_add,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
      h1,h3,h1.symm,h3.symm,ite_true,ite_false,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
      using congrArg (D.B.basis.coord j) heq
  simpa only [map_add,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
      h2,h3,h2.symm,h3.symm,ite_true,ite_false,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
      using congrArg (D.B.basis.coord k) heq

namespace G
variable {D} {d e : K}
theorem small_cast (m : ℤ) (h : (m : ZMod p) = 0) :
    ∃ t : ZMod p, (m : W p K) = inc p (algebraMap (ZMod p) K t) := by
  obtain ⟨t,rfl⟩ := (CharP.intCast_eq_zero_iff _ _ _).mp h
  refine ⟨t,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,← nsmul_eq_mul,map_intCast,
    ← inc_red, map_intCast]

theorem shift (F : D.G d ≃* D.G e) (hd : 3 ≤ D.B.dim) (hi : ∀ x, Inter F x x) :
    ∃ t, d = e + D.poly t := by
  obtain ⟨a,b,c,r,hn,h⟩ := scalar_lift F hi
  have H := congrArg (red p) h
  simp only [map_mul,map_add,map_natCast,red_u] at H
  have hh : D.poly (c,r,0) = D.poly (0,a,b) := by
    simp only [poly,map_zero,map_natCast,zero_mul,zero_add,add_zero]
    rw [← H]; ring
  have hc : (c : ZMod p) = 0 := congrArg Prod.fst (D.poly_inj hd hh)
  have hr : (r : ZMod p) = a := congrArg (fun t => t.2.1) (D.poly_inj hd hh)
  have hb : (0 : ZMod p) = b := congrArg (fun t => t.2.2) (D.poly_inj hd hh)
  have ha : (a : ZMod p) ≠ 0 := by
    intro he
    have e1 : (a : K) = 0 := by simpa using congrArg (algebraMap (ZMod p) K) he
    have e2 : (b : K) = 0 := by simpa using congrArg (algebraMap (ZMod p) K) hb.symm
    exact hn (by rw [e1,e2,zero_mul,zero_add])
  obtain ⟨s,hs⟩ := small_cast (K := K) (p := p) (c : ℤ) (by simpa using hc)
  obtain ⟨t,ht⟩ := small_cast (K := K) (p := p) ((r : ℤ)-a) (by simp [hr])
  obtain ⟨v,hv⟩ := small_cast (K := K) (p := p) (-(b : ℤ)) (by simp [← hb])
  push_cast at hs ht hv
  have H' : (a : W p K) * inc p (d-e) =
      (c : W p K)+ (r-a)*D.u e + (-(b : W p K))*(D.u e*D.u d) := by
    rw [show inc p (d-e) = D.u d - D.u e by simp [u]]
    linear_combination h
  rw [hs,ht,hv,mul_inc,inc_mul,inc_mul,map_mul (red p),red_u,red_u,map_natCast,← map_add,← map_add] at H'
  have he := inc_inj H'
  refine ⟨(s/a,t/a,v/a),?_⟩
  have ha' : (a : K) ≠ 0 := by simpa using (map_ne_zero (algebraMap (ZMod p) K)).mpr ha
  apply mul_left_cancel₀ ha'
  simp only [poly,map_div₀,map_natCast]
  field_simp
  linear_combination he

