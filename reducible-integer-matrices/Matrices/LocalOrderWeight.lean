module

public import Matrices.LocalOrderPrime
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

/-- Fixed good matrix, including the inverse measure weights. -/
theorem weighted_count {p d D a z : ℕ} (hp : p.Prime) {S A : Type}
    [AddCommGroup S] [AddCommGroup A] [IsAddTorsionFree A]
    (b : Basis (Fin d) ℤ S) (c : Basis (Fin d) ℤ A)
    (f : S →ₗ[ℤ] A) (hf : Function.Injective f)
    (hi : f.range.toAddSubgroup.index = p^D*z) (hz : Nat.Coprime p z)
    (hz0 : z ≠ 0)
    {u : S →ₗ[ℤ] S} {v : A →ₗ[ℤ] A} (hc : ∀ x,f (u x) = v (f x))
    {w : Fin a → Dual ℤ S} (hw : Generates u.dualMap.toAddMonoidHom w)
    (s : Finset (Submodule ℤ A)) (hs : ∀ H ∈ s,f.range ≤ H)
    (hv : ∀ H ∈ s,∀ x ∈ H,v x ∈ H) (he : ∀ H ∈ s,∃ i,H.toAddSubgroup.index = p^i) :
    ∑ H ∈ s,H.toAddSubgroup.index^a ≤ (D+1)^(d+1) * (2^d * p^(a*D)) := by
  classical
  let k (H : Submodule ℤ A) := H.toAddSubgroup.index.factorization p
  have hk (H) (h : H ∈ s) : H.toAddSubgroup.index = p^k H := by
    obtain ⟨i,hg⟩ := he H h
    unfold k
    rw [hg,Nat.factorization_pow_self hp]
  have hk' (H) (h : H ∈ s) : k H ∈ range (D+1) := by
    rw [mem_range,Nat.lt_succ_iff,← Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    apply (hz.pow_left _).dvd_of_dvd_mul_right
    rw [← hi,← hk H h]
    exact AddSubgroup.index_dvd_of_le (H := f.range.toAddSubgroup) (hs H h)
  rw [← sum_fiberwise_of_maps_to hk',pow_succ',mul_assoc]
  refine le_trans (sum_le_sum (g := fun _ => (D+1)^d * (2^d * p^(a*D))) ?_) ?_
  · intro i hi'
    have hdi := Nat.lt_succ_iff.mp (mem_range.mp hi')
    let t := s.filter (fun H => k H = i)
    have ht (H) (h : H ∈ t) : H.toAddSubgroup.index = p^i := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      rw [hk H h₁,h₂]
    have hm := local_over_count hp b c f hf hi hz hz0 hdi hc hw t
      (fun H h => hs H (mem_filter.mp h).1) (fun H h => hv H (mem_filter.mp h).1) ht
    calc
      _ = ∑ _H ∈ t,(p^i)^a := sum_congr rfl fun H h => by rw [ht H h]
      _ = t.card * (p^i)^a := by simp
      _ ≤ ((D+1)^d * (2^d * p^(a*(D-i)))) * (p^i)^a := by
        exact Nat.mul_le_mul_right _ (hm.trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by
        rw [mul_assoc,mul_assoc,← pow_mul,← pow_add,mul_comm i a,← mul_add,Nat.sub_add_cancel hdi]
  · simp

end
end Matrices.LocalOrder
