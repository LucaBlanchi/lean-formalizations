module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section


namespace Matrices
open MvPolynomial
noncomputable section

/-- Polynomial functions interpolate arbitrary data on any finite set of points. -/
theorem mvPolynomial_interpolate {K σ : Type*} [Field K]
    (s : Finset (σ → K)) (a : s → K) :
    ∃ p : MvPolynomial σ K, ∀ x : s, eval x.val p = a x := by
  classical
  have sep : ∀ (x y : s), x ≠ y → ∃ i : σ, x.val i ≠ y.val i := by
    intro x y h
    by_contra hn
    apply h
    apply Subtype.ext
    funext i
    by_contra hi
    exact hn ⟨i,hi⟩
  let d (x y : s) : MvPolynomial σ K := if h : x = y then 1 else
    let i := (sep x y h).choose
    C ((x.val i-y.val i)⁻¹) * (X i-C (y.val i))
  have hd (x y : s) : eval x.val (d x y) = 1 := by
    by_cases h : x = y
    · simp [d,h]
    · have hne := (sep x y h).choose_spec
      simp [d,h,sub_ne_zero.mpr hne]
  have hz (x y : s) (h : x ≠ y) : eval y.val (d x y) = 0 := by
    simp [d,h]
  let p (x : s) := ∏ y : s, d x y
  have he (x z : s) : eval z.val (p x) = if x = z then 1 else 0 := by
    simp only [p, map_prod]
    split_ifs with h
    · subst z
      exact Finset.prod_eq_one fun y _ => hd x y
    · exact Finset.prod_eq_zero (Finset.mem_univ z) (hz x z h)
  refine ⟨∑ x : s, C (a x) * p x, ?_⟩
  intro z
  simp [map_sum,map_mul,he]

/-- A spanning family of polynomial functions bounds the number of points. -/
theorem card_le_of_polynomial_span {K σ τ : Type*} [Field K] [Fintype τ]
    (s : Finset (σ → K)) (p : τ → MvPolynomial σ K)
    (h : ∀ q : MvPolynomial σ K,
      (fun x : s => eval x.val q) ∈ Submodule.span K
        (Set.range fun i : τ => fun x : s => eval x.val (p i))) :
    s.card ≤ Fintype.card τ := by
  classical
  have hs : Submodule.span K
      (Set.range fun i : τ => fun x : s => eval x.val (p i)) = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨q,hq⟩ := mvPolynomial_interpolate s a
    have he : (fun x : s => eval x.val q) = a := funext hq
    rw [← he]
    exact h q
  have hf := finrank_le_of_span_eq_top hs
  simpa only [Module.finrank_pi, Module.finrank_self, mul_one, Fintype.card_coe] using hf

end
end Matrices
