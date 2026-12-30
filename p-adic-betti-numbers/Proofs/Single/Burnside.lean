module

public import Proofs.Single.Embedding

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Schreier

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Finite G]

lemma pow_maximal (hg : IsPGroup p G) (M : Subgroup G) (hm : IsCoatom M) (x : G) : x^p ∈ M := by
  let : Group.IsNilpotent G := hg.isNilpotent
  let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hm
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (hg.to_subgroup M)
  obtain ⟨m,hh⟩ := IsPGroup.iff_card.mp hg
  have he : n < m := by
    have hu := lt_of_le_of_ne M.card_le_card_group (fun h => hm.1 (M.eq_top_of_card_eq h))
    rw [hn,hh] at hu
    exact (pow_lt_pow_iff_right₀ hp.out.one_lt).mp hu
  obtain ⟨N,hN,hMN⟩ := Sylow.exists_subgroup_card_pow_succ (G := G) (p := p) (n := n) (H := M)
    (by rw [hh]; exact pow_dvd_pow _ he) hn
  have hl : M < N := lt_of_le_of_ne hMN (by
    intro ht
    rw [← ht, hn] at hN
    exact (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self n)).ne hN)
  rw [hm.2 N hl,Subgroup.card_top,pow_succ'] at hN
  have h := M.index_mul_card
  rw [hn,hN] at h
  have ha := mul_right_cancel₀ (pow_ne_zero n hp.out.ne_zero) h
  simpa only [ha] using M.pow_index_mem x

end PadicBetti.Single
