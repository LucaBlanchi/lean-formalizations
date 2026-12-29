module

public import Proofs.Backward

/-! The two exact criteria for rational functions on their entire positive
integral graph. Numerator and denominator need not be relatively prime. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {A B P : ℚ[X]}

lemma finite_cost {U : ℤ[X]} (deg : 0 < U.natDegree) (pos : Pos U) :
    ∃ K : ℕ, ∀ n m : ℕ, 0 < n → (U.eval (n:ℤ)) = m → length m ≤ length n+K := by
  have h : 0 < U.leadingCoeff := lt_of_le_of_ne (pos _) (Ne.symm (leadingCoeff_ne_zero.mpr
    (by intro h;rw [h,natDegree_zero] at deg;omega)))
  obtain ⟨K,hK⟩ := horner h pos
  refine ⟨K,fun n m hn e => ?_⟩
  obtain ⟨x,xe,a,ha,⟨j,hj,ej⟩,_⟩ := hK n hn
  rw [e] at xe
  rw [←show x = m by exact_mod_cast xe]
  exact (Reaches.le ⟨a,ha.take hj,ej⟩).trans hj

lemma value_polynomial (eq : A = B*P) {n m : ℕ} (h : Value A B n m) :
    P.eval (n:ℚ) = m := by
  obtain ⟨b,e⟩ := h
  rw [eq,eval_mul] at e
  exact mul_left_cancel₀ b e

lemma rational_criteria (many : ManyValues A B) (nc : ¬∃ c : ℚ, A = B*C c) :
    ((∃ K : ℕ, ∀ n m : ℕ, 0 < n → 0 < m → Value A B n m →
        length m ≤ length n+K) ↔ ∃ U : ℤ[X], Pos U ∧ A = B*ratPoly U) ∧
    ((∃ K : ℕ, ∀ n m : ℕ, 0 < n → 0 < m → Value A B n m →
        length n ≤ length m+K) ↔ ∃ a c : ℕ, 0 < a ∧ C (a:ℚ)*A = B*(X-C (c:ℚ))) := by
  obtain ⟨P,eq,d,l,hp⟩ := as_polynomial many nc
  obtain ⟨r,b,_,hr⟩ := hp.exists
  have ev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ m : ℕ, P.eval (n:ℚ) = m → Value A B n m := by
    filter_upwards [eventually_gt_atTop 0,rat_nonzero many.nz] with n hn nz
    exact ⟨hn,fun m em => ⟨nz,by rw [eq,eval_mul,em]⟩⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨K,hK⟩
    have fw : Forward P := ⟨K,ev.mono fun n h m hm em => hK n m h.1 hm (h.2 _ em)⟩
    obtain ⟨U,u,p⟩ := forward_necessity d l hr fw
    exact ⟨U,u,by rw [eq,p]⟩
  · rintro ⟨U,u,p⟩
    have e := mul_left_cancel₀ many.nz (eq.symm.trans p)
    rw [e,rat_degree] at d
    obtain ⟨K,hK⟩ := finite_cost d u
    refine ⟨K,fun n m hn _ h => hK _ _ hn ?_⟩
    have vv := value_polynomial p h
    rw [rat_eval] at vv
    exact_mod_cast vv
  · rintro ⟨K,hK⟩
    have bw : Backward P := ⟨K,ev.mono fun n h m hm em => hK n m h.1 hm (h.2 _ em)⟩
    obtain ⟨a,c,ha,e⟩ := backward_necessity d l hr bw
    exact ⟨a,c,ha,by rw [eq,←e,mul_left_comm]⟩
  rintro ⟨a,c,ha,e⟩
  have hh : C (a:ℚ)*P = X-C (c:ℚ) := by
    rw [eq,mul_left_comm] at e
    exact mul_left_cancel₀ many.nz e
  have pos : Pos (line a c) := by
    intro i
    rw [line,coeff_add,coeff_C_mul,coeff_X,coeff_C]
    split_ifs <;> simp; omega
  obtain ⟨K,hK⟩ := finite_cost (line_growth ha).1 pos
  refine ⟨K,fun n m _ hm h => hK _ _ hm ?_⟩
  have eu := congrArg (fun Q : ℚ[X] => Q.eval (n:ℚ)) hh
  simp only [eval_mul,eval_C,eval_sub,eval_X,value_polynomial eq h] at eu
  rw [line,eval_add,eval_mul,eval_C,eval_X,eval_C]
  exact_mod_cast (eq_sub_iff_add_eq.mp eu)

end PolyPowers
