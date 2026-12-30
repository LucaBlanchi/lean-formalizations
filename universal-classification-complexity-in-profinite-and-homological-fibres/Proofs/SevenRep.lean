module

public import Proofs.FourRep

@[expose] public noncomputable section

namespace ProfiniteFibres.Affine
open Classical

open Matrix Machine

variable {Y : Type} [Finite Y] {ρ : ℕ → Base Y →* MulAut RankFour}

lemma seven (h : Blocks ρ) (k : ℕ) :
    ∃ M : Split (ρ k) →* Matrix Seven Seven ℤ,
      Function.Injective M ∧ ∀ x, (M x).det = 1 := by
  obtain ⟨σ,hs,hs'⟩ := faithful Y
  obtain ⟨M,hd,hm⟩ := four_rep h k
  let f (x : Split (ρ k)) : Matrix Seven Seven ℤ :=
    fromBlocks (fromBlocks (M x.right) (column x.left) 0 (1 : Matrix Unit Unit ℤ)) 0 0
      (rep (σ x.right))
  let T : Split (ρ k) →* Matrix Seven Seven ℤ := {
    toFun := f
    map_one' := by
      change fromBlocks (fromBlocks (M 1) (column 1) 0 (1 : Matrix Unit Unit ℤ)) 0 0
        (rep (σ 1)) = 1
      rw [map_one,map_one,rep_one,column_one,fromBlocks_one,fromBlocks_one]
    map_mul' := by
      intro x y
      simp [f,SemidirectProduct.mul_left,SemidirectProduct.mul_right,map_mul,rep_mul,
        fromBlocks_multiply,column_mul,hm] }
  refine ⟨T,?_,?_⟩
  · intro x y he
    change f x = f y at he
    simp only [f,fromBlocks_inj] at he
    exact SemidirectProduct.ext (column_inj he.1.2.1) (hs (rep_injective he.2.2.2))
  · intro x
    change (f x).det = 1
    unfold f
    rw [det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,hd,det_one,rep_det _ (hs' _),one_mul,one_mul]

theorem embedding (h : Blocks ρ) (k : ℕ) :
    ∃ j : Split (ρ k) →* SpecialLinearGroup (Fin 7) ℤ, Function.Injective j := by
  obtain ⟨M,hi,hd⟩ := seven h k
  let e : Seven ≃ Fin 7 := Fintype.equivFinOfCardEq (by simp [Seven,Four])
  let N := (reindexRingEquiv ℤ e).toMonoidHom.comp M
  have hn (x) : (N x).det = 1 := (det_reindex_self e (M x)).trans (hd x)
  let j : Split (ρ k) →* SpecialLinearGroup (Fin 7) ℤ := {
    toFun := fun x => ⟨N x,hn x⟩
    map_one' := Subtype.ext (map_one N)
    map_mul' := fun x y => Subtype.ext (map_mul N x y) }
  exact ⟨j,fun a b he => hi ((reindexRingEquiv ℤ e).injective (congrArg Subtype.val he))⟩

end ProfiniteFibres.Affine
