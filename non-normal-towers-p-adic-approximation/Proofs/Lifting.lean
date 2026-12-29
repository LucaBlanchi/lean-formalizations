module

public import Proofs.Neighbourhoods

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter

variable {p : ℕ} {Γ : Type} [Group Γ]

def reduce (N : Test p Γ) : Γ →* DiscreteQuotient N := QuotientGroup.mk' N.val

lemma reduce_onto (N : Test p Γ) : Function.Surjective (reduce N) :=
  QuotientGroup.mk'_surjective _

lemma reduce_ker (N : Test p Γ) : (reduce N).ker = N.val := QuotientGroup.ker_mk' _

lemma extend_open {H : Subgroup Γ} (h : IsOpenP p H) :
    ∃ U : Subgroup (Completion p Γ), Open U ∧ U.comap (embedding p Γ) = H ∧ U.index = H.index := by
  obtain ⟨K,hK,hKH⟩ := h
  let N : Test p Γ := ⟨K,hK⟩
  let U := (H.map (reduce N)).comap (eval N)
  have he : (reduce N).ker ≤ H := (reduce_ker N).le.trans hKH
  refine ⟨U, (isOpen_discrete ((H.map (reduce N)) : Set (DiscreteQuotient N))).preimage (continuous_eval N),?_,?_⟩
  · exact Subgroup.comap_map_eq_self he
  · rw [Subgroup.index_comap_of_surjective _ (eval_onto N),
      Subgroup.index_map_eq _ (reduce_onto N) he]

lemma extend_basic {N : Subgroup Γ} (hn : Basic p N) :
    ∃ U : Subgroup (Completion p Γ), Open U ∧ U.comap (embedding p Γ) = N ∧ U.index = N.index ∧
      U.Normal := by
  let K : Test p Γ := ⟨N,hn⟩
  obtain ⟨U,ho,he,hi⟩ := extend_open (p := p) (H := N) ⟨N,hn,le_rfl⟩
  have heq : U = (eval K).ker := le_antisymm
    ((open_test ho (V := (eval K).ker) (ker_open K)).mpr (by rw [he,ker_comap]))
    ((open_test (U := (eval K).ker) (ker_open K) ho).mpr (by rw [he,ker_comap]))
  exact ⟨U,ho,he,hi,by rw [heq]; infer_instance⟩

def CompletedTower (p : ℕ) {G : Type} [TopologicalSpace G] [Group G] (N H : ℕ → Subgroup G) :=
  Descending N ∧ Descending H ∧
  ∀ i, (N i).Normal ∧ H i ≤ N i ∧ N (i+1) ≤ H i ∧ (H i).relIndex (N i) = p ∧ ¬(H i).Normal

lemma lift_tower [hp : Fact p.Prime] {N H : ℕ → Subgroup Γ} (h : Tower p N H) :
    ∃ V U : ℕ → Subgroup (Completion p Γ), CompletedTower p V U ∧
      (∀ i, (V i).comap (embedding p Γ) = N i) ∧ (∀ i, (U i).comap (embedding p Γ) = H i) := by
  choose V hv hv' hv'' hnorm using fun i => extend_basic (h.2.2.2 i).1
  choose U hu hu' hu'' using fun i => extend_open (h.2.2.2 i).2.1
  have hUV (i : ℕ) : U i ≤ V i :=
    (open_test (hu i) (hv i)).mpr (by rw [hu',hv']; exact (h.2.2.2 i).2.2.1)
  have hVU (i : ℕ) : V (i+1) ≤ U i :=
    (open_test (hv (i+1)) (hu i)).mpr (by rw [hv',hu']; exact (h.2.2.2 i).2.2.2.1)
  have hs (x : Completion p Γ) (hx : ∀ i, x ∈ V i) : x = 1 := by
    apply eval_separates
    intro M
    obtain ⟨i,hi⟩ := (h.1 M.val M.property).exists
    exact ((open_test (hv i) (V := (eval M).ker) (ker_open M)).mpr
      (by rw [hv',ker_comap]; exact hi)) (hx i)
  refine ⟨V,U,⟨⟨antitone_nat_of_succ_le (fun i => (hVU i).trans (hUV i)),hv,hs⟩,
    ⟨antitone_nat_of_succ_le (fun i => (hUV (i+1)).trans (hVU i)),hu,
      fun x hx => hs x (fun i => hUV i (hx i))⟩,?_⟩,hv',hu'⟩
  intro i
  obtain ⟨hn,-,hl,-,he,hne⟩ := h.2.2.2 i
  refine ⟨hnorm i,hUV i,hVU i,?_,?_⟩
  · have := hn.finiteIndex
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (N i).index from Nat.pos_of_ne_zero this.index_ne_zero)
    conv_lhs => rhs; rw [← hv'']
    rw [Subgroup.relIndex_mul_index (hUV i),hu'',← he,Subgroup.relIndex_mul_index hl]
  · intro hn'
    apply hne
    rw [← hu']
    infer_instance

end NonNormalTower
