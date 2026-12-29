module
public import Proofs.Limit
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}

variable {I : Type} {F : Ultrafilter I} {V : I → Set G}
local notation "L" => (F : Filter I)

theorem limit_exit (s : Shrinking F V) (u : Window U)
    (e : ∀ᶠ i in L, ∃ m : ℕ, ¬ cage (V i) ^ m ⊆ U) :
    ∃ (n : I → ℕ) (f : I → G) (g : G), Tendsto f L (𝓝 g) ∧ g ∉ U ∧
        (∀ᶠ i in L, first U (V i) (n i) ∧ f i ∈ cage (V i) ^ n i) ∧
        IsCompact ((cluster F V n).topologicalClosure : Set G) ∧
        ∀ k : ℕ, g^k ∈ (closure U)^3 := by
  have pt (i : I) : ∃ n : ℕ, ∃ x : G, (∃ m : ℕ, ¬ cage (V i) ^ m ⊆ U) →
      (first U (V i) n ∧ x ∈ cage (V i)^n) ∧ x ∉ U := by
    by_cases h : ∃ m : ℕ, ¬ cage (V i) ^ m ⊆ U
    · obtain ⟨x,hx,xu⟩ := Set.not_subset.mp (Nat.find_spec h)
      exact ⟨Nat.find h,x,fun _ => ⟨⟨⟨Nat.find_spec h,fun l hl =>
        not_not.mp (Nat.find_min h hl)⟩,hx⟩,xu⟩⟩
    exact ⟨0,1,fun t => (h t).elim⟩
  choose n f hf using pt
  have a := e.mono fun i h => hf i h
  have b := budget s u (a.mono fun _ h => h.1.1)
  have compact : IsCompact ((closure U)^3) := by
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ,sq]
    exact (u.compact.mul u.compact).mul u.compact
  have bound : ∀ᶠ i in L, f i ∈ (closure U)^3 := by
    filter_upwards [a,b 1] with i h m
    rw [one_mul] at m
    exact Set.pow_subset_pow_left subset_closure (m h.1.2)
  obtain ⟨g,_,t⟩ := isCompact_iff_ultrafilter_le_nhds'.mp compact (F.map f) bound
  rw [Ultrafilter.coe_map] at t
  change Tendsto f L (𝓝 g) at t
  have sub : (cluster F V n : Set G) ⊆ (closure U)^3 := by
    rintro x ⟨l,tl,k,d⟩
    apply compact.isClosed.mem_of_tendsto tl
    filter_upwards [b k,d] with i m h
    exact Set.pow_subset_pow_left subset_closure (m h)
  exact ⟨n,f,g,t,u.openSet.isClosed_compl.mem_of_tendsto t (a.mono fun _ h => h.2),
    a.mono fun _ h => h.1,compact.closure_of_subset sub,
    fun k => sub ((cluster F V n).pow_mem (cluster_one t (a.mono fun _ h => h.1.2)) k)⟩
end Gleason
