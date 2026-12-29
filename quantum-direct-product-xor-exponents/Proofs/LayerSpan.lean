module

public import Proofs.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reducing every generator to the unpaired and centered directions for a fixed coordinate. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)} {i : Fin n}


def balancedSpace (U : Submodule ℝ (Vec (Label n h))) := U ⊓ U.comap flip

theorem cover (hn : b+2*h=n) (hb : 0 < b) (i : Fin n) (U : Submodule ℝ (Vec (Label n h)))
    (base : ∀ S j g, Face S j g → i ∈ S → g ∈ balancedSpace U)
    (lift : ∀ S j g, Face S (j+1) g → i ∈ S →
      offset (ratio b (j+1)) i g ∈ balancedSpace U) :
    W b z ≤ U := by
  let V := balancedSpace U
  have he (S j g) (hg : Face S j g) : g ∈ V := by
    by_cases h : i ∈ S
    · exact base S j g hg h
    obtain ⟨T,l,v,hv,hi,hl,ne,_,e⟩ := hg.peel h
    have hu : ∑ c ∈ T.erase i, link i c v ∈ V := by
      have hh := hv.link_sum hn hb i
      rw [←add_sum_erase _ _ hi,link_self,zero_add] at hh
      rw [hh]
      apply V.smul_mem
      have hm := lift T j v hv hi
      exact ⟨hm.2,by change flip (flip _) ∈ U;rw [twice];exact hm.1⟩
    have ht : ∑ c ∈ T.erase i, link c l v ∈ V := by
      apply V.sum_mem
      intro c hc
      by_cases hcl : c=l
      · rw [hcl,link_self];exact V.zero_mem
      obtain ⟨ci,ct⟩ := mem_erase.mp hc
      exact base _ _ _ (hv.more ct hl hcl) (by simp [hi,Ne.symm ci,ne])
    have hd := V.add_mem hu ht
    have eq (c) : link i c v + link c l v = link i l v := sub_add_sub_cancel _ _ _
    rw [←sum_add_distrib,sum_congr rfl fun c _ => eq c,sum_const,← Nat.cast_smul_eq_nsmul ℝ] at hd
    have hc : (#(T.erase i):ℝ) ≠ 0 :=
      by exact_mod_cast (card_pos.mpr ⟨l,mem_erase.mpr ⟨ne.symm,hl⟩⟩).ne'
    have hw := (V.smul_mem_iff hc).mp hd
    rcases e with rfl|rfl
    · exact hw
    exact V.neg_mem hw
  refine Submodule.span_le.mpr ?_
  rintro x ⟨c,hc⟩
  cases hc with
  | low h => exact (he _ _ _ h).1
  | high h => exact (he _ _ _ h).2

theorem forward (u : ℝ) (i : Fin n) (v : Vec (Label n h)) :
    op i v = u • v + offset u i v := (add_sub_cancel _ _).symm

theorem back (u : ℝ) (i : Fin n) (v : Vec (Label n h)) :
    op i (offset u i v) = (1-u^2) • v + (-u) • offset u i v := by
  rw [offset,map_sub,map_smul,op_twice]
  ext;simp;ring

theorem close_oracle (hn : b+2*h=n) (hb : 0 < b) (i : Fin n) (hB : Acts b z B) :
    ∀ x ∈ W (n:=n) (h:=h) b z, oracle i x ∈ W b z := by
  let M := W (n:=n) (h:=h) b z
  suffices M ≤ M.comap (oracle i) from fun _ hx => this hx
  have aux (w : Vec (Label n h)) (hw : op i w ∈ M) (hfw : flip (op i w) ∈ M) :
      w ∈ balancedSpace (M.comap (oracle i)) :=
    ⟨hfw,by
      change flip (op i (flip w)) ∈ M
      rwa [commute,twice]⟩
  refine cover hn hb i _ ?_ ?_
  · intro S j g hg hi
    apply aux
    · cases j with
      | zero =>
        rw [(hg.balanced hn).end_sign (by simpa using hg.count hn) hi]
        exact (hg.inside b z).1
      | succ j =>
        rw [forward (ratio b (j+1))]
        exact M.add_mem (M.smul_mem _ (hg.inside b z).1) (hg.raised hn hb hi hB).2.2.2.1
    cases j with
    | zero =>
      rw [(hg.balanced hn).end_sign (by simpa using hg.count hn) hi]
      exact (hg.inside b z).2
    | succ j =>
      rw [forward (ratio b (j+1)),map_add,map_smul]
      exact M.add_mem (M.smul_mem _ (hg.inside b z).2) (hg.raised hn hb hi hB).2.2.2.2
  intro S j g hg hi
  apply aux
  · rw [back]
    exact M.add_mem (M.smul_mem _ (hg.inside b z).1)
      (M.smul_mem _ (hg.raised hn hb hi hB).2.2.2.1)
  rw [back,map_add,map_smul,map_smul]
  exact M.add_mem (M.smul_mem _ (hg.inside b z).2) (M.smul_mem _ (hg.raised hn hb hi hB).2.2.2.2)

end DirectProduct.Layers
