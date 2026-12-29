module

public import Proofs.UniformLimit
public import Proofs.Neighbourhoods

/-! Compactness converts the power-filtration estimate on an open subgroup
into a statement about every descending sequence in the ambient group. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {U E : Type} [Group U] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] {p : ℕ} [Fact p.Prime] {D : ℕ → Subgroup U}

lemma Descending.eventually_sub {H : ℕ → Subgroup E} (h : Descending H)
    {K : Subgroup E} (k : Open K) : ∀ᶠ i in atTop, H i ≤ K := by
  have hd : Directed (· ⊇ ·) (fun i => (H i : Set E)) :=
    fun i j => ⟨max i j,h.1 (le_max_left _ _),h.1 (le_max_right _ _)⟩
  obtain ⟨n,hn⟩ := compact_step h.2.1 hd h.2.2 k
  exact (eventually_ge_atTop n).mono fun _ m => (h.1 m).trans hn

theorem compact_proof (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι)) (b : Subgroup E → ℕ) {rate : ℕ → ℕ}
    (h : Approximates p D (fun H => b (H.map ι)) rate) :
    ∃ x : ℤ_[p], (∀ d m, p^m ∣ rate d → ∀ H, Open H → H ≤ (D d).map ι →
      (p:ℤ_[p])^m ∣ (b H : ℤ_[p])-x) ∧
      ∀ H : ℕ → Subgroup E, Descending H → Tendsto (fun i => (b (H i) : ℤ_[p])) atTop (𝓝 x) := by
  obtain ⟨x,bd,lim⟩ := h
  have pre (H : Subgroup E) (ho : Open H) : DepthOpen D (H.comap ι) := by
    obtain ⟨n,hn⟩ := (basis.eventually_sub ho).exists
    exact ⟨n,Subgroup.map_le_iff_le_comap.mp hn⟩
  have inc (H : Subgroup E) (d : ℕ) (sub : H ≤ (D d).map ι) :
      H.comap ι ≤ D d := by
    intro u hu
    obtain ⟨v,hv,he⟩ := sub (show ι u ∈ H from hu)
    exact inj he ▸ hv
  have eq (H : Subgroup E) (d : ℕ) (sub : H ≤ (D d).map ι) :
      (H.comap ι).map ι = H := by
    apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr le_rfl)
    intro z hz
    obtain ⟨v,_,rfl⟩ := sub hz
    exact ⟨v,hz,rfl⟩
  refine ⟨x,?_,?_⟩
  · intro d m dv H ho sub
    simpa only [eq H d sub] using bd d m dv _ (pre H ho) (inc H d sub)
  · intro H hd
    apply (lim (fun i => (H i).comap ι) (fun i => pre _ (hd.2.1 i))
      (fun d => (hd.eventually_sub (basis.2.1 d)).mono fun i hi => inc _ d hi)).congr'
    exact (hd.eventually_sub (basis.2.1 0)).mono fun i hi => by simp only [eq (H i) 0 hi]

end NonNormalTower
