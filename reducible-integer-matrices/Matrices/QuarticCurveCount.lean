module

public import Matrices.QuarticThreePrimes
public import Matrices.QuarticCurvePrime
public import Matrices.QuarticCurveScale

@[expose] public section

namespace Matrices.Quartic
open Polynomial Finset
noncomputable section

/-- Uniform in every coefficient of the cubic, including singular cubics. -/
theorem curve_count {ε : ℝ} (he : 0 < ε) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ R : ℤ[X], R.natDegree = 3 →
      ∀ S : Finset (ℤ × ℤ), (∀ z ∈ S, R.eval z.1 = 27*z.2^2 ∧ z.2 ≠ 0 ∧
        |(z.1:ℝ)| ≤ (M*T)^2 ∧ |(z.2:ℝ)| ≤ (M*T)^3) → (S.card:ℝ) ≤ C*T^(1+ε) := by
  obtain ⟨s,hs,A,hA,h⟩ := curve_scale he hM
  let k := (2*s+3)*2
  have hk : 0 < k := by unfold k;omega
  refine ⟨48*A*k,by positivity,?_⟩
  intro T ht R hr S hS
  obtain ⟨hb,hY,hp⟩ := h ht
  obtain ⟨p,q,r,h₁,h₂,h₃,hp',hpq,hqr,hr'⟩ := three_primes hb
  let U (l : ℕ) := S.filter fun z => ¬(l:ℤ) ∣ z.2
  have hc : S ⊆ U p ∪ (U q ∪ U r) := by
    intro z hz
    obtain ⟨_,hne,_,hy⟩ := hS z hz
    have hu := three_cover (by linarith : 0 ≤ A*T^(1+ε)) h₁ h₂ h₃ hp' hpq hqr hne
      (hy.trans (pow_le_pow_left₀ (by positivity) hY _))
    simpa only [U,mem_union,mem_filter,hz,true_and] using hu
  have hu (l : ℕ) (hl : l.Prime) (hp'' : p ≤ l) : (U l).card ≤ l*2*k := by
    have hh := hp'.trans_le (show (p:ℝ) ≤ l by exact_mod_cast hp'')
    exact curve_prime hs hl (by exact_mod_cast hb.trans_lt hh) R hr (by positivity : 0 ≤ M*T)
      (hp l hh) S (fun z hz => ⟨(hS _ hz).1,(hS _ hz).2.2⟩)
  have hc' := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add
    (hu p h₁ le_rfl) ((card_union_le _ _).trans (Nat.add_le_add
      (hu q h₂ hpq.le) (hu r h₃ (hpq.trans hqr).le)))))
  have hn : S.card ≤ 6*r*k := hc'.trans (by
    rw [← add_mul,← add_mul];exact Nat.mul_le_mul_right _ (by omega))
  exact (show (S.card:ℝ) ≤ 6*r*k by exact_mod_cast hn).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 6))
      (Nat.cast_nonneg k)).trans_eq (by ring))

end
end Matrices.Quartic
