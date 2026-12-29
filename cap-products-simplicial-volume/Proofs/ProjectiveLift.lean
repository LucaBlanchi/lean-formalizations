module

public import Proofs.ProjectiveDefs
public import Proofs.ProjectiveSimplex

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

def HasLift (p : Body m → Space n) :=
  ∃ v : Body m → Vec n, Continuous v ∧ (∀ t, v t ≠ 0) ∧ ∀ t, proj (v t) = (p t).val

theorem near {p q : Body m → Space n} (hp : HasLift p) (hq : Continuous q)
    (h : ∀ t, ‖(q t).val - (p t).val‖ < 1) : HasLift q := by
  obtain ⟨v,hv,hn,he⟩ := hp
  have hn' (t) : (q t).val (v t) ≠ 0 := by
    intro hz
    have hh := ((q t).val - (p t).val).le_opNorm (v t)
    rw [sub_apply, hz, ← he t, proj_self (hn t), zero_sub, norm_neg] at hh
    have H := h t
    rw [← he t] at H
    exact (not_lt_of_ge hh) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (hn t)) H)
  refine ⟨fun t => (q t).val (v t), hq.subtype_val.clm_apply hv, hn', ?_⟩
  intro t
  obtain ⟨w,_,hw⟩ := (q t).property
  have h' := hn' t
  dsimp only
  rw [← hw, proj_apply] at h' ⊢
  exact proj_scale (fun h => h' (by rw [h, zero_smul])) _

set_option maxHeartbeats 600000 in
open scoped unitInterval in
theorem hasLift (p : Body m → Space n) (hp : Continuous p) : HasLift p := by
  have := compact m
  obtain ⟨y,⟨F⟩⟩ := (contractible_iff_id_nullhomotopic _).mp (contract m)
  let H := fun t x => p (F (t,x))
  have hc : Continuous (fun z : I × Body m => (H z.1 z.2).val) :=
    (hp.comp F.continuous).subtype_val
  have hc' (t : I) : Continuous (H t) :=
    hp.comp (F.continuous.comp (continuous_const.prodMk continuous_id))
  have step (t : I) : ∃ U : Set I, IsOpen U ∧ t ∈ U ∧ ∀ s ∈ U,
      (HasLift (H t) ↔ HasLift (H s)) := by
    let W : Set (I × Body m) := {z | ‖(H z.1 z.2).val - (H t z.2).val‖ < 1}
    have hw : IsOpen W := isOpen_lt (hc.sub ((hc' t).subtype_val.comp continuous_snd)).norm
      continuous_const
    have hw' : ({t} : Set I) ×ˢ (Set.univ : Set (Body m)) ⊆ W := by
      rintro ⟨s,x⟩ ⟨hs,_⟩
      change s = t at hs
      simp [W,hs]
    obtain ⟨U,_,hu,_,ht,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ hw hw'
    refine ⟨U,hu,ht (Set.mem_singleton _),fun s hs => ?_⟩
    have h (x) : ‖(H s x).val - (H t x).val‖ < 1 := hsub (a := (s,x)) ⟨hs,hv (Set.mem_univ _)⟩
    exact ⟨fun hs => near hs (hc' s) h,
      fun hs => near hs (hc' t) (fun x => by rw [norm_sub_rev]; exact h x)⟩
  have cl : IsClopen {t | HasLift (H t)} := by
    constructor
    · rw [← isOpen_compl_iff]
      apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨U,hu,ht',h⟩ := step t
      exact ⟨U,fun s hs he => ht ((h s hs).mpr he),hu,ht'⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨U,hu,ht',h⟩ := step t
      exact ⟨U,fun s hs => (h s hs).mp ht,hu,ht'⟩
  have h₁ : HasLift (H 1) := by
    obtain ⟨v,hv,he⟩ := (p y).property
    exact ⟨fun _ => v, continuous_const, fun _ => hv, fun t => by simpa [H] using he⟩
  have h₀ : HasLift (H 0) := by
    change (0 : I) ∈ {t | HasLift (H t)}
    rw [cl.eq_univ ⟨1,h₁⟩]
    exact Set.mem_univ _
  simpa [H] using h₀

end
end CapVolume.Projective
