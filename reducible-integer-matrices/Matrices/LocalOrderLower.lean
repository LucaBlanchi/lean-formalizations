module

public import Matrices.LocalOrderCongruence
public import Matrices.LocalOrderAverage

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

variable {a d m q r : ℕ} {O : Type} [CommRing O]

def sampleGood (r : ℕ) (y : Samples (Fin a → O) a q) : Prop :=
  ¬ (r:ℤ) ∣ LinearMap.det (columns (Quotient.out y))

theorem sample_lower [Fintype (Samples (Fin a → O) a q)] [NeZero r]
    [DecidablePred (sampleGood (a := a) (q := q) (O := O) r)]
    {H : Submodule ℤ (Fin a → O)} (b : Basis (Fin d) ℤ H)
    (e : Fin m ≃ Fin a × Fin d) (c : Basis (Fin d) ℤ (Fin a → O))
    (hr : r ∣ q) (hq : H.toAddSubgroup.index ∣ q)
    {C : ℕ} (h : r^m ≤ C * (goodResidues r (columnForm (fun j => (b j).val) e c)).card) :
    (samplesIn (a := a) (q := q) H).card ≤ C * ((samplesIn (a := a) (q := q) H).filter (sampleGood r)).card := by
  classical
  let Ω := Samples (Fin a → O) a q
  let β (j) := (b j).val
  let G (x : Fin m → ZMod r) := expand β e (fun i => (x i).val)
  let shift (x : Fin m → ZMod r) (y : Ω) : Ω := y + (G x : Ω)
  refine translate_lower _ _ shift (fun _ _ _ h' => add_right_cancel h') ?_ ?_
  · intro x y hy
    have hg : ((Quotient.out y + G x : Fin a → Fin a → O) : Samples (Fin a → O) a q) = shift x y := by
      rw [QuotientAddGroup.mk_add,show ((Quotient.out y : Fin a → Fin a → O) : Ω) = y from Quotient.out_eq' y]
    rw [← hg,mk_mem_samplesIn H hq]
    exact fun i => H.add_mem ((mem_samplesIn H y).mp hy i) (expand_mem b e _ i)
  · intro y hy
    obtain ⟨t,ht⟩ := expand_surj b e (Quotient.out y) ((mem_samplesIn H y).mp hy)
    let T : Fin m → ZMod r := fun i => t i
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    refine h.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun x => x-T) ?_
      (fun _ _ _ _ h' => sub_left_inj.mp h')))
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    let l : Fin m → ℤ := fun i => ((x-T) i).val
    have hg : ((expand β e (t+l)) : Ω) = shift (x-T) y := by
      rw [expand_add,show expand β e t = _ from ht,QuotientAddGroup.mk_add,show ((Quotient.out y : Fin a → Fin a → O) : Ω) = y from Quotient.out_eq' y]
    rw [← hg,sampleGood,det_rep c _ hr,← column_good_iff β e c]
    have hh : (fun i => ((t+l) i : ZMod r)) = x := by
      funext i
      simp [l,T]
    rw [hh]
    exact hx

end
end Matrices.LocalOrder
