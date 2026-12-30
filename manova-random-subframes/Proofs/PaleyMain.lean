module

public import Proofs.PaleyContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

theorem match_interval {w : ∀ l, Sample l} (hw : ∀ l, supplied (w l)) (e : Bool) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ ρ ∈ Set.Ioo a b,
      statistic (w l) e true ρ 1 < 0 ∧ 0 < statistic (w l) e true ρ 0 ∧
      ∃ s ∈ Set.Ioo (0:ℝ) 1, statistic (w l) e true ρ s=0 := by
  obtain ⟨ρ,hr,h1,h0⟩ := crossing e
  let L : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝 ρ
  have ha (s : ℝ) := actual (s:=s) hw e true (show Tendsto Prod.fst L atTop from tendsto_fst)
    (show Tendsto Prod.snd L (𝓝 ρ) from tendsto_snd) hr
  have h1' := (ha (s:=1) ⟨zero_le_one,le_rfl⟩).eventually (gt_mem_nhds h1)
  have h0' := (ha (s:=0) ⟨le_rfl,zero_le_one⟩).eventually (lt_mem_nhds h0)
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp (h1'.and h0')
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp hA
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  have hmax : max a (ρ/2)<ρ := max_lt hab.1 (half_lt_self hr)
  have hp := (half_pos hr).trans_le (le_max_right a _)
  refine ⟨max a (ρ/2),b,hp,hmax.trans hab.2,N,?_⟩
  intro l hl x hx
  have hh : statistic (w l) e true x 1<0 ∧ 0<statistic (w l) e true x 0 :=
    hAB (a:=(l,x)) ⟨hN l hl,hs ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩⟩
  obtain ⟨s,hg,hz⟩ := intermediate_value_Icc' zero_le_one
    (fixed_continuous (w l) e (hp.trans hx.1)).continuousOn
    (show (0:ℝ) ∈ Set.Icc (statistic (w l) e true x 1) (statistic (w l) e true x 0)
      from ⟨hh.1.le,hh.2.le⟩)
  refine ⟨hh.1,hh.2,s,⟨hg.1.lt_of_ne ?_,hg.2.lt_of_ne ?_⟩,hz⟩
  · rintro rfl;exact hh.2.ne hz.symm
  rintro rfl;exact hh.1.ne hz

theorem continuum :
    ∃ w : ∀ l, Sample l,
    (∀ e f : Bool, ∀ ρ : ℝ, 0<ρ →
      StrictAntiOn (coefficient e f ρ) (Set.Icc (0:ℝ) 1) ∧
      ContinuousOn (coefficient e f ρ) (Set.Icc (0:ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, Tendsto (fun l => statistic (w l) e f ρ s)
        atTop (𝓝 (coefficient e f ρ s))) ∧
    ∀ e : Bool, ∃ a b : ℝ, 0<a ∧ a<b ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ ρ ∈ Set.Ioo a b,
      statistic (w l) e true ρ 1 < 0 ∧ 0 < statistic (w l) e true ρ 0 ∧
      ∃ s ∈ Set.Ioo (0:ℝ) 1, statistic (w l) e true ρ s=0 := by
  choose w hw using samples
  refine ⟨w,?_,match_interval hw⟩
  intro e f ρ hr
  exact ⟨coefficient_anti e f hr,coefficient_cont e f hr,fun s hs =>
    actual hw e f tendsto_id tendsto_const_nhds hr hs⟩


end Paley

end ManovaMoments
