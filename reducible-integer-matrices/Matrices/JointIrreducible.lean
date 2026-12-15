module

public import Matrices.FlagDiagonalExact

@[expose] public section


open Polynomial
namespace Matrices

variable {r : ℕ} {m : Fin r → ℕ} {f : Fin r → ℚ[X]}

/-- Full product action forces each positive-degree block to be irreducible. -/
theorem RationalFullGalois.irreducible (h : RationalFullGalois m f)
    (hf : ∀ i, (f i).Monic ∧ (f i).natDegree = m i) (i : Fin r) (hi : 0 < m i) :
    Irreducible (f i) := by
  classical
  obtain ⟨g,he,a,ha,ht⟩ := h
  let j₀ : Fin (m i) := ⟨0,hi⟩
  let x := a i j₀
  have hx : aeval x (f i) = 0 := by
    rw [← he i, ← aeval_eq_aeval_map (by exact Subsingleton.elim _ _)]
    exact ha.2 i j₀
  have hint : IsIntegral ℚ x := ⟨f i, (hf i).1, hx⟩
  let P := minpoly ℚ x
  have hr (j : Fin (m i)) : aeval (a i j) P = 0 := by
    let σ : ∀ l, Equiv.Perm (Fin (m l)) :=
      Function.update (1 : ∀ l, Equiv.Perm (Fin (m l))) i (Equiv.swap j₀ j)
    have hσ : σ ∈ rootAction a := ht.symm ▸ Subgroup.mem_top σ
    obtain ⟨τ,hτ⟩ := hσ
    have h0 : τ x = a i j := by simp [x,hτ,σ]
    rw [← h0, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinj : Function.Injective (a i) := fun j l h => by
    simpa using ha.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,l⟩) h
  have hd := (distinct_roots_bound P (minpoly.monic hint) _ hinj hr).1
  have eq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hf i).1
    (minpoly.dvd _ _ hx) ((hf i).2.le.trans hd)
  rw [eq]
  exact minpoly.irreducible hint

theorem irreducible_pattern_of_not_bad {p : ℚ[X]} (hm : ∀ i, 0 < m i)
    (h : HasPattern m p false) (hb : ¬ HasBadPattern m p) : HasPattern m p true := by
  obtain ⟨f,hf,hc,he⟩ := h
  have hmf : ∀ i, (f i).Monic ∧ (f i).natDegree = m i :=
    fun i => ⟨(hf i).1,(hf i).2.1⟩
  have hg : RationalFullGalois m f := by
    by_contra hn
    exact hb ⟨f,hmf,hc,he,hn⟩
  exact ⟨f,fun i => ⟨(hmf i).1,(hmf i).2,fun _ => hg.irreducible hmf i (hm i)⟩,hc,he⟩

end Matrices

