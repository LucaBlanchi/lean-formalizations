module

public import Proofs.Completion

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter

variable {p : ℕ} {Γ : Type} [Group Γ] {G : Type} [TopologicalSpace G]
  [Group G] [IsTopologicalGroup G]

def Open (H : Subgroup G) := IsOpen (H : Set G)

lemma Open.closed {H : Subgroup G} (h : Open H) : IsClosed (H : Set G) :=
  (⟨H,h⟩ : OpenSubgroup G).isClosed

lemma open_test {U V : Subgroup (Completion p Γ)} (hu : Open U) (hv : Open V) :
    U ≤ V ↔ U.comap (embedding p Γ) ≤ V.comap (embedding p Γ) := by
  refine ⟨fun h => Subgroup.comap_mono h,fun h x hx => ?_⟩
  by_contra he
  obtain ⟨g,hg,hg'⟩ := (dense_embedding p Γ).exists_mem_open
    (IsOpen.inter hu hv.closed.isOpen_compl) ⟨x,hx,he⟩
  exact hg' (h hg)

lemma directed_basis [Fact p.Prime] :
    Directed (· ⊇ ·) (fun N : Test p Γ => ((eval N).ker : Set (Completion p Γ))) := by
  intro N K
  let L : Test p Γ := ⟨N.val ⊓ K.val, N.property.inf K.property⟩
  refine ⟨L,?_,?_⟩
  · apply (open_test (U := (eval L).ker) (V := (eval N).ker) (ker_open _) (ker_open _)).mpr
    rw [ker_comap,ker_comap]; exact inf_le_left
  · apply (open_test (U := (eval L).ker) (V := (eval K).ker) (ker_open _) (ker_open _)).mpr
    rw [ker_comap,ker_comap]; exact inf_le_right

lemma compact_step [CompactSpace G] {ι : Type} [Nonempty ι] {T : ι → Subgroup G}
    (ho : ∀ i, Open (T i)) (hd : Directed (· ⊇ ·) (fun i => (T i : Set G)))
    (hs : ∀ x : G, (∀ i, x ∈ T i) → x = 1) {U : Subgroup G} (hu : Open U) :
    ∃ i, T i ≤ U := by
  have hc : IsCompact (U : Set G)ᶜ := (show IsOpen (U : Set G) from hu).isClosed_compl.isCompact
  obtain ⟨i,hi⟩ := hc.elim_directed_family_closed (fun i => (T i : Set G))
    (fun i => (ho i).closed) (by
      rw [Set.disjoint_left]
      exact fun _ hx hx' => hx ((hs _ (Set.mem_iInter.mp hx')).symm ▸ U.one_mem)) hd
  rw [Set.disjoint_left] at hi
  exact ⟨i,fun x hx => by_contra fun hx' => hi hx' hx⟩

lemma pulls [Fact p.Prime] {U : Subgroup (Completion p Γ)} (hu : Open U) :
    IsOpenP p (U.comap (embedding p Γ)) := by
  obtain ⟨N,hN⟩ := compact_step (T := fun N : Test p Γ => (eval N).ker)
    (fun _ => ker_open _) directed_basis eval_separates hu
  refine ⟨N.val,N.property,?_⟩
  rw [← ker_comap N]
  exact Subgroup.comap_mono hN

lemma pulls_basic [Fact p.Prime] {U : Subgroup (Completion p Γ)} (hu : Open U)
    (hn : U.Normal) : Basic p (U.comap (embedding p Γ)) := by
  obtain ⟨_,⟨-,m,hm⟩,hle⟩ := pulls hu
  have h := Subgroup.index_dvd_of_le hle
  rw [hm] at h
  obtain ⟨l,-,hl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp h
  exact ⟨inferInstance,l,hl⟩

def Descending (U : ℕ → Subgroup G) :=
  Antitone U ∧ (∀ i, Open (U i)) ∧ ∀ x : G, (∀ i, x ∈ U i) → x = 1

lemma pulls_cofinal [Fact p.Prime] {U : ℕ → Subgroup (Completion p Γ)} (h : Descending U) :
    Cofinal p (fun i => (U i).comap (embedding p Γ)) := by
  intro N hn
  let M : Test p Γ := ⟨N,hn⟩
  have hd : Directed (· ⊇ ·) (fun i => (U i : Set (Completion p Γ))) :=
    fun i j => ⟨max i j,h.1 (le_max_left _ _),h.1 (le_max_right _ _)⟩
  obtain ⟨i,hi⟩ := compact_step h.2.1 hd h.2.2 (U := (eval M).ker) (ker_open M)
  exact (eventually_ge_atTop i).mono fun _ he =>
    (Subgroup.comap_mono ((h.1 he).trans hi)).trans_eq (ker_comap M)

end NonNormalTower
