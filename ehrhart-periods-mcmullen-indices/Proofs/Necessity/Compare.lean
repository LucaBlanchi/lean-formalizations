module
public import Proofs.Necessity.Tip

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

theorem compare (hg : Good V s) (hm : m ∈ s) (hh : 0 < h) (hd : h < D)
    (gm : Grid ((h:ℝ) • V m)) (he : ∀ i ≠ m, Grid ((D:ℝ) • V i)) :
    (Pac V m s h D h).ncard ≤ (Pac V m s h D 0).ncard ∧
    ((Pac V m s h D h).ncard = (Pac V m s h D 0).ncard →
      ∃ w ∈ Pac V m s h D h, w m = 0) := by
  let S := Pac V m s h D h
  let T := Pac V m s h D 0
  have pos := hh.trans hd
  have seed : ∃ u : J → ℝ, u m = 0 ∧ ∀ w ∈ S, w m = 0 → u ∈ S := by
    by_cases h : ∃ u ∈ S, u m = 0
    · obtain ⟨u,hu,e⟩ := h
      exact ⟨u,e,fun _ _ _ => hu⟩
    exact ⟨0,rfl,fun w hw e => (h ⟨w,hw,e⟩).elim⟩
  obtain ⟨u,hu,seed⟩ := seed
  let f := fold m s h D u
  have incl : f '' S ⊆ T := Set.image_subset_iff.mpr fun w hw =>
    fold_packet hm hh pos gm he hu (seed w hw) hw
  have inj : Set.InjOn f S := fun _ hw _ hv e =>
    fold_inj hu ((packet_iff hm).mp hw).1 ((packet_iff hm).mp hv).1 e
  have fin : T.Finite := packet_fin hg pos
  refine ⟨inj.ncard_image ▸ Set.ncard_le_ncard incl fin,fun eq => ?_⟩
  have eq' : f '' S = T := by
    by_contra hn
    have hl := Set.ncard_lt_ncard (ssubset_of_subset_of_ne incl hn) fin
    rw [inj.ncard_image] at hl
    exact hl.ne eq
  obtain ⟨w,hw,e⟩ := eq'.ge (target hm hh pos he)
  refine ⟨w,hw,(fold_zero hu ((packet_iff hm).mp hw).1).mp ?_⟩
  change f w m = 0
  rw [e]; simp [tip]

end EhrhartCaps.Nec
