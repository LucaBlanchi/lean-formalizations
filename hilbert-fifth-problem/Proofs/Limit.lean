module
public import Proofs.Cage
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}

variable {I : Type} {F : Ultrafilter I} {V : I → Set G}
local notation "L" => (F : Filter I)

structure Shrinking (F : Ultrafilter I) (V : I → Set G) : Prop where
  mem : ∀ i, V i ∈ 𝓝 (1:G)
  small : ∀ W ∈ 𝓝 (1:G), ∀ᶠ i in (F : Filter I), V i ⊆ W

theorem net (G : Type) [Group G] [TopologicalSpace G] :
    ∃ (I : Type) (F : Ultrafilter I) (V : I → Set G), Shrinking F V := by
  let I := {V : Set G // V ∈ 𝓝 (1:G)}
  have : IsCodirectedOrder I :=
    ⟨fun a b => ⟨⟨a.val ∩ b.val,inter_mem a.property b.property⟩,
      inter_subset_left,inter_subset_right⟩⟩
  have : Nonempty I := ⟨⟨univ,univ_mem⟩⟩
  have : NeBot (atBot : Filter I) := Filter.atBot_neBot
  refine ⟨I,Ultrafilter.of (atBot : Filter I),Subtype.val,fun i => i.property,fun W h => ?_⟩
  exact (eventually_le_atBot (⟨W,h⟩ : I)).filter_mono (Ultrafilter.of_le _)

def cluster (F : Ultrafilter I) (V : I → Set G) (n : I → ℕ) : Subgroup G where
  carrier := {g | ∃ f : I → G, Tendsto f (F : Filter I) (𝓝 g) ∧ ∃ k : ℕ,
    ∀ᶠ i in (F : Filter I), f i ∈ cage (V i) ^ (k*n i)}
  one_mem' := ⟨fun _ => 1,tendsto_const_nhds,0,Eventually.of_forall fun _ => by simp⟩
  mul_mem' := by
    rintro g h ⟨f,t,k,b⟩ ⟨f',t',k',b'⟩
    refine ⟨_,t.mul t',k+k',?_⟩
    filter_upwards [b,b'] with i u v
    rw [add_mul,pow_add]
    exact Set.mul_mem_mul u v
  inv_mem' := by
    rintro g ⟨f,t,k,b⟩
    exact ⟨_,t.inv,k,b.mono fun i u => reverse_pow (fun _ => cage_inv) u⟩

omit [LocallyCompactSpace G] [T2Space G] in
theorem cluster_one {n : I → ℕ} {f : I → G} {x : G}
    (t : Tendsto f L (𝓝 x)) (e : ∀ᶠ i in L, f i ∈ cage (V i)^n i) :
    x ∈ cluster F V n := ⟨f,t,1,by simpa⟩

def first (U V : Set G) (m : ℕ) :=
  ¬ cage V ^ m ⊆ U ∧ ∀ l : ℕ, l < m → cage V ^ l ⊆ U

theorem budget (s : Shrinking F V) (u : Window U)
    {n : I → ℕ} (a : ∀ᶠ i in L, first U (V i) (n i)) (k : ℕ) :
    ∀ᶠ i in L, cage (V i)^(k*n i) ⊆ U^3 := by
  obtain ⟨W,w,_,hw⟩ := finite_trap u (2*(k+1)) (by omega)
  filter_upwards [a,s.small W w,s.small U (u.openSet.mem_nhds u.one)] with i hi q z
  have r : 2 ≤ n i := by
    by_contra! h
    apply hi.1
    exact (Set.pow_subset_pow_right (cage_one (mem_of_mem_nhds (s.mem i)))
      (by omega : n i ≤ 1)).trans (by rw [pow_one]; exact cage_sub.trans z)
  have o := cage_one (mem_of_mem_nhds (s.mem i))
  have y : k*n i ≤ 2*(k+1)*(n i - 1) := by
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (Set.pow_subset_pow_right o y).trans (hw _ o (fun _ => cage_inv)
    (fun x hx j => q (by simpa only [zpow_natCast] using hx (j:ℤ))) _ (by omega)
    (hi.2 _ (by omega)))
end Gleason
