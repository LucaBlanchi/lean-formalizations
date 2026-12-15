module

public import Matrices.QuarticD4Action

@[expose] public section

namespace Matrices.Quartic
open Polynomial
noncomputable section

/-- Identify the concrete signed action with Mathlib's dihedral group of order eight. -/
theorem dihedral_group {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 4) (h : Dihedral f) :
    Nonempty (DihedralGroup 4 ≃* Gal(RootField f/ℚ)) ∧ Nat.card (Gal(RootField f/ℚ)) = 8 := by
  obtain ⟨t,u,w,hi,hr,ho⟩ := h
  let K := RootField f
  let a := ![u,-u,w,-w]
  let b (i : Fin 4) := (a i + (t : K))/4
  let p := f.map (Int.castRingHom ℚ)
  have he : (∏ _i : Fin 1, f).map (algebraMap ℤ ℚ) = p := by simp [p]
  have hb : Function.Injective b := by
    intro i j hh
    exact hi (add_right_cancel ((div_left_inj' (by norm_num : (4:K) ≠ 0)).mp hh))
  have hr' (i : Fin 4) : aeval (b i) p = 0 := by
    unfold p
    rw [← aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (by exact Subsingleton.elim _ _)]
    exact hr i
  have hext (σ τ : Gal(K/ℚ)) (hσ : σ u = τ u) (hτ : σ w = τ w) : σ = τ := by
    refine AlgEquiv.ext fun x => (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom x).mp
      ((SetLike.ext_iff.mp ?_ x).mpr Algebra.mem_top)
    rw [eq_top_iff, ← SplittingField.adjoin_rootSet ((∏ _i : Fin 1, f).map (algebraMap ℤ ℚ)),
      Algebra.adjoin_le_iff]
    intro y hy
    have hz : aeval y p = 0 := by rw [← he];exact (mem_rootSet.mp hy).2
    have hn : p.natDegree = 4 := (hm.natDegree_map _).trans hd
    obtain ⟨i,rfl⟩ := (distinct_roots_bound p (hm.map _) b hb hr').2 hn y hz
    change σ (b i) = τ (b i)
    unfold b
    rw [map_div₀,map_div₀,map_add,map_add,map_intCast,map_intCast,map_ofNat,map_ofNat]
    have hv : σ (a i) = τ (a i) := by fin_cases i <;> simp [a,hσ,hτ]
    rw [hv]
  choose g hg using signed_action ho
  have hu (d) : g d u = a (squareAction d 0) := hg d 0
  have hw (d) : g d w = a (squareAction d 2) := hg d 2
  have hinj : Function.Injective g := by
    intro d e h
    apply squareAction_faithful
    · exact hi ((hu d).symm.trans (by rw [h];exact hu e))
    · exact hi ((hw d).symm.trans (by rw [h];exact hw e))
  have hsurj : Function.Surjective g := by
    intro σ
    obtain ⟨d,h₁,h₂⟩ := (label_orbit ho _ _).mp ⟨σ,rfl,rfl⟩
    exact ⟨d,hext _ _ ((hu d).trans h₁) ((hw d).trans h₂)⟩
  let e : DihedralGroup 4 ≃* Gal(K/ℚ) :=
    { Equiv.ofBijective g ⟨hinj,hsurj⟩ with
      map_mul' := by
        intro d e
        change g (d*e) = g d*g e
        apply hext
        · change g (d*e) u = g d (g e u)
          rw [hu,hu,squareAction_mul]
          exact (hg d _).symm
        · change g (d*e) w = g d (g e w)
          rw [hw,hw,squareAction_mul]
          exact (hg d _).symm }
  exact ⟨⟨e⟩,(Nat.card_congr e.toEquiv.symm).trans DihedralGroup.nat_card⟩

end
end Matrices.Quartic
