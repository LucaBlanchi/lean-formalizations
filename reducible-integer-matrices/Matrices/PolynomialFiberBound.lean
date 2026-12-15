module

public import Matrices.PolynomialInterpolation
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.Data.Finsupp.Order
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

@[expose] public section


namespace Matrices
open MvPolynomial
noncomputable section

/-- Pure-power leading terms bound a finite common zero set. -/
theorem polynomial_fiber_card {K : Type*} [Field K] (n d : ℕ)
    (m : MonomialOrder (Fin n)) (b : Fin n → MvPolynomial (Fin n) K)
    (hb : ∀ i, IsUnit (m.leadingCoeff (b i)))
    (hd : ∀ i, m.degree (b i) = Finsupp.single i d)
    (s : Finset (Fin n → K)) (hz : ∀ x ∈ s, ∀ i, eval x (b i) = 0) :
    s.card ≤ d^n := by
  classical
  let e (a : Fin n → Fin d) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  let p (a : Fin n → Fin d) : MvPolynomial (Fin n) K := monomial (e a) 1
  have hspan (q : MvPolynomial (Fin n) K) :
      (fun x : s => eval x.val q) ∈ Submodule.span K
        (Set.range fun a : Fin n → Fin d => fun x : s => eval x.val (p a)) := by
    obtain ⟨g,r,he,_,hr⟩ := m.div hb q
    have heval (x : s) : eval x.val q = eval x.val r := by
      rw [he]
      simp [Finsupp.linearCombination, Finsupp.sum, hz x.val x.property]
    have heq : (fun x : s => eval x.val q) =
        ∑ c ∈ r.support, fun x : s => eval x.val (monomial c (r.coeff c)) := by
      funext x
      rw [heval]
      calc
        _ = eval x.val (∑ c ∈ r.support, monomial c (r.coeff c)) :=
          congrArg (eval x.val) r.as_sum
        _ = _ := by simp only [map_sum, Finset.sum_apply]
    rw [heq]
    apply Submodule.sum_mem
    intro c hc
    have hcd (i : Fin n) : c i < d := by
      have hn := hr c hc i
      rw [hd i, Finsupp.single_le_iff] at hn
      exact Nat.lt_of_not_ge hn
    let a : Fin n → Fin d := fun i => ⟨c i,hcd i⟩
    have hea : e a = c := by ext i; simp [e,a]
    have hem : (fun x : s => eval x.val (monomial c (r.coeff c))) =
        r.coeff c • (fun x : s => eval x.val (p a)) := by
      funext x
      simp [p,hea,eval_monomial]
    rw [hem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  have h := card_le_of_polynomial_span s p hspan
  simpa only [Fintype.card_fun,Fintype.card_fin] using h

/-- Relations lowering the total degree of every coordinate power give a uniform bound. -/
theorem lower_degree_fiber_card {K : Type*} [Field K] (n d : ℕ)
    (r : Fin n → MvPolynomial (Fin n) K) (hr : ∀ i, (r i).totalDegree < d)
    (s : Finset (Fin n → K))
    (he : ∀ x ∈ s, ∀ i, x i ^ d = eval x (r i)) : s.card ≤ d^n := by
  classical
  let P (i : Fin n) : MvPolynomial (Fin n) K := monomial (Finsupp.single i d) 1
  have hlt (i : Fin n) :
      MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree (r i)) <
      MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree (P i)) := by
    rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    left
    simpa [P, MonomialOrder.degree_monomial, MvPolynomial.degree_degLexDegree] using hr i
  apply polynomial_fiber_card n d MonomialOrder.degLex (fun i => P i-r i)
  · intro i
    rw [MonomialOrder.leadingCoeff_sub_of_lt (hlt i)]
    simp [P]
  · intro i
    rw [MonomialOrder.degree_sub_of_lt (hlt i)]
    simp [P,MonomialOrder.degree_monomial]
  · intro x hx i
    simp only [map_sub]
    rw [← he x hx i]
    simp [P,eval_monomial]

end
end Matrices
