module

public import Proofs.SectionSpec

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Amalgam
open scoped Classical
noncomputable section

variable {E K L J : Type} [Group E] [Group K] [Group L] [Group J] {n : ℕ}

theorem Prepared.glue {e : Q (Double E) →* K} {T : C E (n+3) → C K (n+3)}
    {S : C E (n+2) → C K (n+2)} (h : Prepared e T S) (hn : 1 ≤ n) {k : K →* L}
    {i : I} (B : Bond k (e.comp (edge i)).range) :
    Prepared (k.comp e) (B.glue ∘ T) (B.glue ∘ S) := by
  have hm (f) (hf : cocycle f) := h.laws.maps f hf
  have hv (f) (hf : cocycle f) := vanishes_marked (by omega) (h.vanish f hf i)
  have hb (b) (ha : alt b) (hi : invariant b) := h.laws.lift b ha hi
  constructor
  · exact B.inj.comp h.inj
  · constructor
    · exact B.inj.comp h.laws.inj
    · intro f hf
      obtain ⟨ha,hi,hc⟩ := hm f hf
      exact ⟨B.glue_alt ha,B.glue_inv hi,B.glue_closed (by omega) ha hi (hv f hf) hc⟩
    · intro f hf t
      obtain ⟨ha,hi,_⟩ := hm f hf
      exact (B.glue_restrict (by omega) ha hi ((e.comp (embedding E)) ∘ t)).trans
        (h.laws.restrict f hf t)
    · intro f hf D hD
      obtain ⟨ha,hi,_⟩ := hm f hf
      exact ⟨hD.1,B.glue_bound (by omega) ha hi (h.vanish f hf i)
        hD.1 (h.laws.contract f hf D hD).2⟩
    · intro f hf M hm'
      have h' := B.glue_marked (by omega) (hm f hf).1 (hm f hf).2.1 (h.laws.marks f hf M hm')
      rw [Subgroup.map_map] at h'
      exact h'
    · intro f g hf hg r
      simp only [Function.comp_apply,h.laws.linear f g hf hg r]
      exact B.glue_linear (by omega) (hm f hf).1 (hm f hf).2.1 (hv f hf)
        (hm g hg).1 (hm g hg).2.1 (hv g hg) r
    · intro b ha hi
      obtain ⟨h₁,h₂,h₃⟩ := hb b ha hi
      refine ⟨B.glue_alt h₁,B.glue_inv h₂,?_⟩
      simp only [Function.comp_apply,B.glue_d (by omega) h₁ h₂ (h.primitive b ha hi i),h₃]
    · intro b ha hi D R hD hR
      obtain ⟨C,hC,hb'⟩ := h.laws.bounded b ha hi D R hD hR
      obtain ⟨h₁,h₂,_⟩ := hb b ha hi
      exact ⟨_,mul_nonneg (by positivity) hC,
        B.glue_weak_bound (by omega) h₁ h₂ (h.primitive b ha hi i) hC hb'⟩
  · intro f hf j
    have h' := B.glue_marked (by omega) (hm f hf).1 (hm f hf).2.1 (h.vanish f hf j)
    rw [← MonoidHom.range_comp] at h'
    exact h'
  · intro b ha hi j
    obtain ⟨h₁,h₂,_⟩ := hb b ha hi
    have h' := B.glue_vanishes (by omega) h₁ h₂ (h.primitive b ha hi j)
    rw [← MonoidHom.range_comp] at h'
    exact h'

/-- Attach a leaf to one pair of the original six coordinates. -/
def attach (e : Q (Double E) →* K) (i : I) (v : Double E →* J) :
    Q (Double E) →* join (e.comp (edge i)) v :=
  (enter (e.comp (edge i)) v).comp e

def star {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i) :=
  attach (attach (attach (MonoidHom.id (Q (Double E))) 0 (v 0)) 1 (v 1)) 2 (v 2)

def ready (n : ℕ) (e : Q (Double E) →* K) := ∃ T S, Prepared (n:=n) e T S

theorem ready.attach_leaf {e : Q (Double E) →* K} (h : ready n e) (hn : 1 ≤ n)
    (i : I) {v : Double E →* J} (hv : Function.Injective v) (hm : almost v.range) :
    ready n (attach e i v) := by
  obtain ⟨T,S,h⟩ := h
  have hu : Function.Injective (e.comp (edge i)) := h.inj.comp (edge_inj i)
  exact ⟨_,_,h.glue hn (bond hu hv hm)⟩

set_option maxHeartbeats 800000 in
theorem star_extension {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, almost (v i).range)
    (hn : 1 ≤ n) :
    ∃ T S, SectionLaws (n:=n) ((star v).comp (embedding E)) T S := by
  have h : ready n (MonoidHom.id (Q (Double E))) := ⟨_,_,prepared_center E hn⟩
  have h₀ := h.attach_leaf hn 0 (hv 0) (hm 0)
  have h₁ := h₀.attach_leaf hn 1 (hv 1) (hm 1)
  obtain ⟨T,S,h₂⟩ := h₁.attach_leaf hn 2 (hv 2) (hm 2)
  exact ⟨T,S,h₂.laws⟩

end
end ZeroSeminorm.Diagonal
