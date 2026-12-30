module

public import Proofs.Single.Burnside

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
variable {p : ℕ} [hp : Fact p.Prime] {G D : Type} [Group G] [Finite G] [Group D]

theorem perturb (hg : IsPGroup p G) (t : D →* G) (H : Subgroup D)
    (s : Finset D) (hs : Subgroup.closure (s : Set D) = H) (N : Subgroup G)
    (he : ∀ a ∈ s, ∃ y ∈ H.map t, t a * y ^ p ∈ N) : H.map t ≤ N := by
  let L := H.map t
  rcases eq_top_or_exists_le_coatom (N.comap L.subtype) with h|⟨M,hm,hM⟩
  · intro x hx
    exact show (⟨x,hx⟩ : L) ∈ N.comap L.subtype from h.symm ▸ (Subgroup.mem_top _)
  have ht : H ≤ (M.map L.subtype).comap t := by
    rw [← hs]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨y,hy,hu⟩ := he x hx
    let a : L := ⟨t x, ⟨x,hs ▸ Subgroup.subset_closure hx,rfl⟩⟩
    let b : L := ⟨y,hy⟩
    have hz : a * b^p ∈ M := hM (show a*b^p ∈ N.comap L.subtype from hu)
    exact ⟨a,(M.mul_mem_cancel_right (pow_maximal (hg.to_subgroup L) M hm b)).mp hz,rfl⟩
  exfalso
  apply hm.1
  apply top_unique
  intro x _
  obtain ⟨a,ha,ha'⟩ := x.property
  obtain ⟨b,hb,hb'⟩ := ht ha
  have heq : b = x := Subtype.ext (hb'.trans ha')
  exact heq ▸ hb

end PadicBetti.Single
