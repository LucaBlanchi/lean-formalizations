module
public import Proofs.TopStrip
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

theorem radius_bounds {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (h : symDegree k x) :
    x ∈ Icc (tree k / k) 1 := by
  obtain ⟨G,I,_,_,S,_,_,rfl,hj,hn,hs,hg,ht⟩ := h
  have sm : Sym S := ⟨hj,hn,hs,hg⟩
  have ip : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (show 0 < Fintype.card I by omega)
  obtain ⟨y,hy⟩ := top_exists S
  have he := tendsto_nhds_unique ht (sym_limit sm ip hy)
  have he' : tree (Fintype.card I) ≤ y := le_of_forall_gt_imp_ge_of_dense fun _ hb =>
    sym_kesten hs (super_of_bound_of_words sm.word hy.1 hb) hk
  rw [he]
  exact ⟨div_le_div_of_nonneg_right he' ip.le,(div_le_one ip).mpr
    (hy.2 ⟨ip.le,fun n => steps_bound _ n _⟩)⟩

theorem spectrum :
    ∀ᶠ k : ℕ in atTop, {x : ℝ | symDegree k x} = Icc (tree k / k) 1 := by
  obtain ⟨C,_,hh⟩ := through_tree
  filter_upwards [hh,top_strip C,eventually_ge_atTop 2] with k hlo hhi hk
  apply Subset.antisymm
  · exact fun _ hx => radius_bounds hk hx
  rintro x ⟨hl,hu⟩
  rcases le_total x (1-C/k) with hv|hv
  · exact hlo x ⟨hl,hv⟩
  · exact hhi x ⟨hv,hu⟩

end
end SpectralRadii.Walk
