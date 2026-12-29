module
public import Proofs.Interpolation
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice
open Set Filter Topology

def ball : Set V := {z | dot z z ≤ 1}

theorem compact_ball : IsCompact ball := by
  have hc : IsClosed ball := isClosed_le (by unfold dot; fun_prop) continuous_const
  refine isCompact_Icc (a := fun _ : Fin 4 => (-1:ℝ)) (b := fun _ => 1) |>.of_isClosed_subset hc ?_
  intro z hz
  have h (i) : |z i| ≤ 1 := by
    change dot z z ≤ 1 at hz
    nlinarith [coord_sq z i,sq_abs (z i)]
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

theorem nested {K : ℕ → Set V} (anti : Antitone K) (closed : ∀ n, IsClosed (K n))
    (small : ∀ n, K n ⊆ ball) (ne : (⋂ n, K n).Nonempty) (x : V) :
    Antitone (fun n => height (K n) x) ∧
    Tendsto (fun n => height (K n) x) atTop (𝓝 (height (⋂ n, K n) x)) := by
  have hn (n) := ne.mono (iInter_subset K n)
  have he (n) : height (⋂ n, K n) x ≤ height (K n) x :=
    upper _ ne _ _ (fun z hz => lower (K := K n) (small n) _ (mem_iInter.mp hz n))
  have ha : Antitone (fun n => height (K n) x) :=
    fun m n h => upper _ (hn n) _ _ (fun z hz => lower (K := K m) (small m) _ (anti h hz))
  have hb : BddBelow (range fun n => height (K n) x) := ⟨_,forall_mem_range.mpr he⟩
  suffices eq : (⨅ n, height (K n) x) = height (⋂ n, K n) x from
    ⟨ha,eq ▸ tendsto_atTop_ciInf ha hb⟩
  refine le_antisymm ?_ (le_ciInf he)
  let c := ⨅ n, height (K n) x
  let T (n) := K n ∩ {z | c ≤ |dot x z|}
  have hT (n) : IsClosed (T n) :=
    (closed n).inter (isClosed_le continuous_const (by unfold dot; fun_prop))
  have ht (n) : (T n).Nonempty := by
    obtain ⟨z,hz,hmax⟩ := (compact_ball.of_isClosed_subset (closed n) (small n)).exists_isMaxOn
      (hn n) (f := fun z => |dot x z|) (by exact (show Continuous _ by unfold dot; fun_prop).continuousOn)
    exact ⟨z,hz,(ciInf_le hb n).trans (upper _ (hn n) _ _ (fun _ hw => hmax hw))⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n _ h => ⟨anti n.le_succ h.1,h.2⟩) ht
    (compact_ball.of_isClosed_subset (hT 0) (fun _ h => small 0 h.1)) hT
  exact le_trans (show c ≤ |dot x z| from (mem_iInter.mp hz 0).2)
    (lower (K := ⋂ n, K n) (fun _ h => small 0 (mem_iInter.mp h 0)) x
      (mem_iInter.mpr fun n => (mem_iInter.mp hz n).1))

end DiagonalAmalgam.Lattice
