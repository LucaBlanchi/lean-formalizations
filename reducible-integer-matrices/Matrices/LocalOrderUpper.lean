module

public import Matrices.LocalOrderWeight
public import Matrices.LocalOrderData

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

variable {a k d p δ E C : ℕ} {O : Type} [CommRing O] [IsAddTorsionFree O]

def fiberCost (p d a δ C : ℕ) :=
  (a*δ+C+1)^(d+1) * (2^d * (p^(a^2*δ) * C^a))

theorem PowerOrder.fiber_upper (P : PowerOrder O k) (hp : p.Prime)
    (hd : a*(k+1) = d) (c : Basis (Fin d) ℤ (Fin a → O))
    (hδ : P.R.toAddSubgroup.index.factorization p = δ) (hC : p^(E-1) ≤ C)
    (g : Fin a → Fin a → O)
    (hg : ¬ ((p^E : ℕ) : ℤ) ∣ LinearMap.det (columns g))
    (s : Finset (Submodule ℤ (Fin a → O)))
    (hs : ∀ H ∈ s,∀ i,g i ∈ H) (hv : ∀ H ∈ s,∀ x ∈ H,P.θ • x ∈ H)
    (he : ∀ H ∈ s,∃ i,H.toAddSubgroup.index = p^i) :
    ∑ H ∈ s,H.toAddSubgroup.index^a ≤ fiberCost p d a δ C := by
  have hn : LinearMap.det (columns g) ≠ 0 := fun h => hg (h ▸ dvd_zero _)
  obtain ⟨e,z,hz,hz'⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr hn) p hp.ne_one
  have hlt : e < E := by
    by_contra! h
    apply hg
    apply Int.dvd_natAbs.mp
    apply Int.natCast_dvd_natCast.mpr
    rw [hz']
    exact dvd_mul_of_dvd_left (pow_dvd_pow p h) _
  have hb : p^e ≤ C := (Nat.pow_le_pow_right hp.pos (by omega : e ≤ E-1)).trans hC
  have hec : e ≤ C := e.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp.two_le e).trans hb)
  obtain ⟨t,z',ht,ht'⟩ := Nat.exists_eq_pow_mul_and_not_dvd P.full p hp.ne_one
  have ht0 : z' ≠ 0 := fun h => ht (h ▸ dvd_zero _)
  have hz0 : z ≠ 0 := fun h => hz (h ▸ dvd_zero _)
  have htδ : t = δ := by
    rw [ht',Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ht0,Finsupp.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd ht,add_zero] at hδ
    exact hδ
  subst t
  obtain ⟨hf,hi⟩ := orderMap_index P.R c g hn
  rw [ht',hz',mul_pow,← pow_mul,mul_mul_mul_comm,← pow_add,mul_comm δ a] at hi
  let b := vectorBasis (a := a) P.basis
  let e' := Fintype.equivFinOfCardEq (α := Fin a × Fin (k+1)) (by simp [hd] : _ = d)
  have hu := weighted_count hp (b.reindex e') c (orderMap P.R g) hf hi
    (((hp.coprime_iff_not_dvd.mpr ht).pow_right a).mul_right (hp.coprime_iff_not_dvd.mpr hz))
    (mul_ne_zero (pow_ne_zero _ ht0) hz0) (P.act_intertwines g) (dual_generates b P.act P.act_step)
    s (fun H h => P.orderMap_le H (hv H h) g (hs H h)) hv he
  refine hu.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul_left _ ?_))
  rw [mul_add,pow_add,← mul_assoc,← sq,mul_comm a e,pow_mul p e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb a)

end
end Matrices.LocalOrder
