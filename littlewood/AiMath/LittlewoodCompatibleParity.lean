module

public import AiMath.LittlewoodCompatibleProducts
public import AiMath.LittlewoodFixedParity

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- Outside its exceptional set, one compatible realization forces the
fixed binary parity at every tested coefficient to be odd. Consequently this
parity restriction holds for every possible lift history. -/
theorem CompatibleProducts.fixedOdd {d e : ℕ}
    {a U : Fin d → Bool} {b V : Fin e → Bool}
    {N : ℕ} {T : Finset ℕ} {rpl rph rql rqh : ℕ → ZMod 8}
    (c : CompatibleProducts a U b V N T rpl rph rql rqh)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true)
    (j : ℕ) (hjN : j≤N) (hjT : j∉T) : FixedOdd a b j := by
  have hp (p : ℤ[X]) (r : ℕ → ZMod 8)
      (hm : (p,r) ∈ [(c.pl,rpl),(c.ph,rph),(c.ql,rql),(c.qh,rqh)]) :
      reduceFour ((p.map (Int.castRingHom (ZMod 4))).coeff j)=1 := by
    rw [coeff_map]
    rcases (c.prescribed p r hm).2 j hjN hjT with h | h <;> rw [h] <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · rw [← product_parity_fixed a U b V hd he ha hb j false false, ← c.pl_map]
    exact hp c.pl rpl (by simp)
  · rw [← product_parity_fixed a U b V hd he ha hb j true true, ← c.ph_map]
    exact hp c.ph rph (by simp)
  · rw [← product_parity_fixed a U b V hd he ha hb j false true, ← c.ql_map]
    exact hp c.ql rql (by simp)
  · rw [← product_parity_fixed a U b V hd he ha hb j true false, ← c.qh_map]
    exact hp c.qh rqh (by simp)

#print axioms CompatibleProducts.fixedOdd
end AiMath.Littlewood
