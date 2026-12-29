module
public import Proofs.Barrier
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}

theorem trapping (u : U ∈ 𝓝 (1:G)) :
    ∃ V : Set G, Window V ∧ IsCompact ((Subgroup.closure (cage V)).topologicalClosure : Set G) ∧
      ((Subgroup.closure (cage V)).topologicalClosure : Set G) ⊆ U := by
  obtain ⟨D,d,sub⟩ := shrink u
  obtain ⟨I,F,V,s⟩ := net G
  by_contra no
  have p : ∀ᶠ i in (F : Filter I), ∃ n : ℕ, ¬ cage (V i)^n ⊆ D := by
    refine Eventually.of_forall fun i => ?_
    by_contra! h
    obtain ⟨W,w,b⟩ := shrink (s.mem i)
    have t : cage W ⊆ cage (V i) := fun x hx k => b (subset_closure (hx k))
    have l := exhaust (Q:=cage W) (U:=D) (fun _ => cage_inv)
      (fun n => (Set.pow_subset_pow_left t).trans (h n))
    exact no ⟨W,w,d.compact.closure_of_subset (l.trans subset_closure),
      (closure_mono l).trans sub⟩
  obtain ⟨n,f,x,t,hx,a,c,_⟩ := limit_exit s d p
  let H := (cluster F V n).topologicalClosure
  have m : x ∈ H := (cluster F V n).le_topologicalClosure (cluster_one t (a.mono fun _ h => h.2))
  obtain ⟨O,o,b,e⟩ := barrier H c m (fun eq => hx (eq.symm ▸ d.one))
  have z : ∀ᶠ i in (F : Filter I), f i ∉ closure O :=
    t.eventually (isClosed_closure.isOpen_compl.eventually_mem b)
  have q : ∀ᶠ i in (F : Filter I), ¬ cage (V i) ^ n i ⊆ O :=
    (a.and z).mono fun _ h he => h.2 (subset_closure (he h.1.2))
  obtain ⟨r,l,g,v,hg,j,_,w⟩ := limit_exit s o (q.mono fun i h => ⟨n i,h⟩)
  apply hg
  refine e g ((cluster F V n).le_topologicalClosure (cluster_one v ?_)) w
  filter_upwards [q,j] with i h k
  exact Set.pow_subset_pow_right (cage_one (mem_of_mem_nhds (s.mem i)))
    (le_of_not_gt fun lt => h (k.1.2 _ lt)) k.2
end Gleason
