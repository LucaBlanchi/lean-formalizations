module

public import Proofs.CupDetected
public import Proofs.JoinCycle
public import Proofs.JoinWord

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Join

theorem evaluation (a : Letter n) (j : Fin n) :
    (Lift.generator n).val ((singular n).map (segment 2 (2*n) (2*j.val)).op (top a).down) =
      triangle a j := by
  let f := (segment 2 (2*n) (2*j.val)).toOrderHom
  have hf₀ : f 0 = pre j := by
    apply Fin.ext
    change min (2*j.val+0) (2*n) = 2*j.val
    omega
  have hf₁ : f 1 = left j := by
    apply Fin.ext
    change min (2*j.val+1) (2*n) = 2*j.val+1
    omega
  have hf₂ : f 2 = right j := by
    apply Fin.ext
    change min (2*j.val+2) (2*n) = 2*j.val+2
    omega
  rw [Lift.restrict_down]
  change Lift.chern n ((top a).restrict f).down = _
  rw [Lift.chern_down,Lift.sign_restrict,hf₀,hf₁,hf₂]
  rfl

/-- An explicit nonzero class of exact support 2^n in the singular
homology of complex projective space, with no hypothesis on duality,
characteristic classes or the cohomology ring. -/
theorem exact_volume (n : ℕ) (hn : 0 < n) :
    alpha n ≠ 0 ∧ volume ⊥ (alpha n) = 2^n := by
  obtain ⟨b,hb,hb'⟩ := power (Lift.generator n) n hn
  have hv : Finsupp.linearCombination (ZMod 2) b.val (chain n) = 1 := by
    simp only [chain,map_sum,Finsupp.linearCombination_single,one_smul,hb',evaluation]
    exact triangle_sum n
  obtain ⟨hnz,hlo⟩ := detected (alpha n) n b hb (chain n) rfl hv
  refine ⟨hnz, le_antisymm ?_ hlo⟩
  refine le_trans ?_ (support_bound n)
  unfold volume
  classical
  have hh : (relativeSupport ⊥ (chain n)).card ≤ (chain n).support.card := card_filter_le _ _
  refine le_trans (Nat.sInf_le ?_) hh
  exact ⟨chain n,cycle n,rfl,rfl⟩

end Join

end
end CapVolume.Projective
