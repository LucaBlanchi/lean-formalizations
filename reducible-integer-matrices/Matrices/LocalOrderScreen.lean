module

public import Matrices.LocalOrderPower
public import Matrices.LocalOrderLarge

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open MvPolynomial Finset

def goodResidues {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (P : MvPolynomial ι ℤ) : Finset (ι → ZMod q) :=
  univ.filter (fun x => eval x (MvPolynomial.map (Int.castRingHom (ZMod q)) P) ≠ 0)

theorem mem_goodResidues {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    {P : MvPolynomial ι ℤ} {x : ι → ZMod q} :
    x ∈ goodResidues q P ↔ eval₂Hom (Int.castRingHom (ZMod q)) x P ≠ 0 := by
  rw [goodResidues,mem_filter,eval_map]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

/-- A common modulus for all lattices at a given prime. Its excess p-part
and the inverse proportion of good residues are bounded solely in terms of m,d. -/
theorem screen (m d : ℕ) :
    ∃ C : ℕ,2 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
      ∃ E : ℕ,0 < E ∧ p^(E-1) ≤ C ∧ ∀ P : MvPolynomial (Fin m) ℤ,
        P.totalDegree ≤ d → MvPolynomial.map (Int.castRingHom (ZMod p)) P ≠ 0 →
        (p^E)^m ≤ C * (goodResidues (p^E) P).card := by
  obtain ⟨N,hN,h⟩ := exists_good_power (Fin m) d
  let C := 2 + (2*d)^N + ((2*d)^N)^m
  have hc : 2 ≤ C := by unfold C; omega
  refine ⟨C,hc,?_⟩
  intro p hp
  by_cases hd : 2*d ≤ p
  · refine ⟨1,by decide,by simpa using (show 1 ≤ C by omega),?_⟩
    intro P hP hn
    have hd' : (MvPolynomial.map (Int.castRingHom (ZMod p)) P).totalDegree ≤ d := by
      exact (Finset.sup_mono (f := fun s : Fin m →₀ ℕ => s.sum fun _ n => n)
        (support_map_subset (Int.castRingHom (ZMod p)) P)).trans hP
    have hq := (large_good_count hd (MvPolynomial.map (Int.castRingHom (ZMod p)) P)
      hd' hn).trans
      (Nat.mul_le_mul_right _ hc)
    have hq' (q : ℕ) [NeZero q] (hq0 : q = p) :
        q^m ≤ C * (goodResidues q P).card := by
      subst q
      exact hq
    exact hq' _ (pow_one p)
  · have hb := Nat.pow_le_pow_left (le_of_not_ge hd) N
    have hu : p^(N-1) ≤ C := (Nat.pow_le_pow_right hp.out.pos (Nat.sub_le N 1)).trans
      (hb.trans (by unfold C; omega))
    refine ⟨N,hN,hu,?_⟩
    intro P hP hn
    obtain ⟨x,hx⟩ := h P hP p hp.out hn
    have hs : (goodResidues (p^N) P).Nonempty := ⟨x,mem_goodResidues.mpr hx⟩
    exact (Nat.pow_le_pow_left hb m).trans ((show ((2*d)^N)^m ≤ C by unfold C; omega).trans
      (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hs)))

end
end Matrices.LocalOrder
