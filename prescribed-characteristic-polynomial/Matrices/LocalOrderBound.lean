module

public import Matrices.LocalOrderRaw
public import Matrices.LocalOrderAbsorb
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

def localExponent (n : ℕ) :=
  (range (n+1)).sup fun a => (range (n+1)).sup fun d =>
    loss a d (screen (a*d) d).choose

theorem loss_le {a d n : ℕ} (ha : a ≤ n) (hd : d ≤ n) :
    loss a d (screen (a*d) d).choose ≤ localExponent n := by
  unfold localExponent
  exact le_trans (le_sup (s := range (n+1)) (f := fun m => loss a m (screen (a*m) m).choose)
    (mem_range.mpr (Nat.lt_succ_iff.mpr hd))) (le_sup (f := fun b => (range (n+1)).sup fun m =>
      loss b m (screen (b*m) m).choose) (mem_range.mpr (Nat.lt_succ_iff.mpr ha)))

namespace PowerOrder

variable {a k n p : ℕ} {O : Type} [CommRing O] [IsAddTorsionFree O]
  [Module.Free ℤ O] [Module.Finite ℤ O]

variable (P : PowerOrder O k)

def localCount (a p : ℕ) := {H : Submodule ℤ (Fin a → O) | P.IsLocal p H}.ncard

omit [Module.Free ℤ O] in
include P in
theorem actual_degree : finrank ℤ O = k+1 := by
  let : P.R.toAddSubgroup.FiniteIndex := ⟨P.full⟩
  have he : finrank ℤ P.R = finrank ℤ O := P.R.toAddSubgroup.finrank_eq_of_finiteIndex
  rw [← he,finrank_eq_card_basis P.basis,Fintype.card_fin]

theorem local_finset_bound (hn : a*(k+1) ≤ n) (hp : p.Prime)
    (s : Finset (Submodule ℤ (Fin a → O))) (hs : ∀ H ∈ s,P.IsLocal p H) :
    let δ := P.R.toAddSubgroup.index.factorization p
    s.card ≤ p^(a^2*δ) * (1+δ)^localExponent n := by
  intro δ
  by_cases h : δ = 0
  · rw [h,mul_zero,pow_zero,add_zero,one_pow,mul_one]
    exact card_le_one.mpr fun H hH J hJ =>
      (P.local_eq_top hp (hs H hH) h).trans (P.local_eq_top hp (hs J hJ) h).symm
  let : Fact p.Prime := ⟨hp⟩
  let d := a*(k+1)
  have hc : finrank ℤ (Fin a → O) = d := by
    rw [Module.finrank_pi_fintype]
    simp [P.actual_degree,d]
  let c := Module.finBasisOfFinrankEq ℤ (Fin a → O) hc
  obtain ⟨E,_,he,hh⟩ := (screen (a*d) d).choose_spec.2 p
  have ha : a ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans hn
  exact (P.screen_count (p := p) rfl c he hh s hs).trans ((absorb (Nat.pos_of_ne_zero h)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (loss_le ha hn))))

/-- Local lattice bound, with δ=0 giving the exact unit bound. -/
theorem local_bound (hn : a*(k+1) ≤ n) (hp : p.Prime) :
    let δ := P.R.toAddSubgroup.index.factorization p
    {H : Submodule ℤ (Fin a → O) | P.IsLocal p H}.Finite ∧
    P.localCount a p ≤ p^(a^2*δ) * (1+δ)^localExponent n := by
  classical
  intro δ
  let S := {H : Submodule ℤ (Fin a → O) | P.IsLocal p H}
  have hf : S.Finite := by
    by_contra hi
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hi
      (p^(a^2*δ) * (1+δ)^localExponent n + 1)
    have ht := P.local_finset_bound hn hp s (fun _ h => hs h)
    change s.card ≤ p^(a^2*δ) * (1+δ)^localExponent n at ht
    omega
  refine ⟨hf,?_⟩
  change S.ncard ≤ _
  rw [Set.ncard_eq_toFinset_card S hf]
  exact P.local_finset_bound hn hp hf.toFinset (fun _ h => hf.mem_toFinset.mp h)

end PowerOrder
end
end Matrices.LocalOrder
