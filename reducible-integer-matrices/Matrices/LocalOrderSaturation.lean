module

public import Matrices.LocalOrderData
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

variable {a k d p : ℕ} {O : Type} [CommRing O]

theorem saturated_basis {H : Submodule ℤ (Fin a → O)} (b : Basis (Fin d) ℤ H)
    (hs : Submodule.span O (H : Set (Fin a → O)) = ⊤) :
    Submodule.span O (Set.range fun i => (b i).val) = ⊤ := by
  apply top_unique
  conv_lhs => rw [← hs]
  apply Submodule.span_le.mpr
  intro x hx
  let L := Submodule.span O (Set.range fun i => (b i).val)
  have he := congrArg Subtype.val (b.sum_repr (⟨x,hx⟩ : H))
  rw [← show (∑ i,b.repr (⟨x,hx⟩ : H) i • b i).val = x from he]
  rw [Submodule.coe_sum]
  apply L.sum_mem
  intro i _
  rw [Submodule.coe_smul_of_tower]
  exact L.toAddSubgroup.zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _

namespace PowerOrder

variable (P : PowerOrder O k)

/-- Global model of the local counting set: require full saturation and
no index contributions at primes other than p. -/
def IsLocal (p : ℕ) (H : Submodule ℤ (Fin a → O)) : Prop :=
  (∃ i : ℕ,H.toAddSubgroup.index = p^i) ∧ (∀ x ∈ H,P.θ • x ∈ H) ∧
  Submodule.span O (H : Set (Fin a → O)) = ⊤

theorem conductor {H : Submodule ℤ (Fin a → O)} (h : P.IsLocal p H) (x : Fin a → O) :
    P.R.toAddSubgroup.index • x ∈ H := by
  have hh : x ∈ Submodule.span O (H : Set (Fin a → O)) := h.2.2.symm ▸ Submodule.mem_top
  suffices ∀ z : O,(P.R.toAddSubgroup.index • z) • x ∈ H by
    simpa only [smul_assoc,one_smul] using this 1
  induction hh using Submodule.span_induction with
  | mem y hy =>
    exact fun z => P.smul_mem H h.2.1 hy ⟨_,P.R.toAddSubgroup.nsmul_index_mem z⟩
  | zero => intro z; simp
  | add y z _ _ hy hz => intro t; rw [smul_add]; exact H.add_mem (hy t) (hz t)
  | smul r y _ hy =>
    intro t
    rw [← mul_smul,smul_mul_assoc]
    exact hy _

theorem local_eq_top {H : Submodule ℤ (Fin a → O)} (hp : p.Prime) (h : P.IsLocal p H)
    (hδ : P.R.toAddSubgroup.index.factorization p = 0) : H = ⊤ := by
  obtain ⟨i,hi⟩ := h.1
  have hc : Nat.Coprime p P.R.toAddSubgroup.index := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have hh := hp.pow_dvd_iff_le_factorization P.full |>.mp
      (show p^1 ∣ P.R.toAddSubgroup.index by simpa)
    omega)
  obtain ⟨x,y,hxy⟩ := (show Nat.Coprime H.toAddSubgroup.index P.R.toAddSubgroup.index by
    rw [hi]; exact hc.pow_left i).isCoprime
  refine top_unique fun w _ => ?_
  have hw := H.add_mem (H.smul_mem x (H.toAddSubgroup.nsmul_index_mem w))
    (H.smul_mem y (P.conductor h w))
  rwa [← natCast_zsmul w H.toAddSubgroup.index,← natCast_zsmul w P.R.toAddSubgroup.index,
    smul_smul,smul_smul,← add_smul,hxy,one_smul] at hw

end PowerOrder
end
end Matrices.LocalOrder
