module

public import Proofs.Faces
public import Proofs.Reflect
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps
open Set
variable {ι J : Type} [Fintype ι] [Fintype J] {D : ℕ} {m : ℕ → ℕ}

omit [Fintype ι] in
theorem Cut.Tip.gives_face {C : Cut ι} {P : Set (ι → ℝ)} {j q : ℕ}
    (ht : Cut.Tip j q C) (hc : C.cap ⊆ P) (hr : P ⊆ C.region) :
    ∃ T, Face P T ∧ dim T = j ∧ ∀ n, Meets T n → q ∣ n := by
  obtain ⟨T,a,ha,ht,hd,hq,hg,hc',hl,hm⟩ := ht
  have hs : T ⊆ C.cap := by rw [hc'];exact subset_union_left.trans (subset_convexHull _ _)
  have he (x) (hx : x ∈ P) : a ≤ C.height x := by
    rcases le_total (C.height x) 0 with k|k
    · exact hl x ⟨hr hx,k⟩
    · exact ha.le.trans k
  refine ⟨T,⟨ht,hq.convex,hs.trans hc,?_⟩,hd,hg⟩
  rintro x hx y hy z hz ⟨u,v,hu,hv,ee,rfl⟩
  have h := (hm _ (hs hz)).mp hz
  rw [C.affine _ _ _ _ ee] at h
  have hl' : C.height x = a := by
    apply le_antisymm _ (he _ hx)
    by_contra! h'
    have hlt := mul_lt_mul_of_pos_left h' hu
    have hle := mul_le_mul_of_nonneg_left (he _ hy) hv.le
    linarith [congrArg (· * a) ee]
  exact (hm _ ⟨hr hx,hl'.le.trans ha.le⟩).mpr hl'

def Limits (m : ℕ → ℕ) (C : Cut ι) :=
  ∃ j q, Cut.Tip j q C ∧ ∀ k ≤ j, q ∣ m k

def Supplies (R : ℕ → Prop) (m : ℕ → ℕ) (C : J → Cut ι) :=
  ∀ k, R k → m k ≠ 1 → ∃ t, Cut.Tip k (m k) (C t)

theorem assembly_indices (C : J → Cut ι)
    (hr : ∀ i, Cut.Regular D (C i))
    (hf : ∀ i, aux ι ⊆ (C i).beyond)
    (hd : ∀ i j, i ≠ j → (C j).cap ⊆ (C i).beyond)
    (hm : m (Fintype.card ι) = 1) (hl : ∀ i, Limits m (C i))
    (hs : Supplies (· < Fintype.card ι) m C) :
    Indices m (hull C (aux ι) Finset.univ) := by
  let V := body C (aux ι) Finset.univ
  let P := convexHull ℝ V
  have hv : V ⊆ P := subset_convexHull _ _
  have hp : Convex ℝ P := convex_convexHull _ _
  have hc : ∀ i, (C i).cap ⊆ P := fun i _ hx =>
    hv (.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hx⟩))
  have hg (i) : P ⊆ (C i).region := by
    refine convexHull_min (union_subset (fun _ hx => (hf i hx).1)
      (iUnion₂_subset fun j _ x hx => ?_)) (C i).convex
    by_cases h : i = j
    · subst j; exact hx.1
    · exact (hd i j h hx).1
  intro k hk n _
  constructor
  · intro h
    by_cases e : m k = 1
    · rw [e];exact one_dvd _
    have hlt : k < Fintype.card ι := lt_of_le_of_ne hk (fun t => e (t.symm ▸ hm))
    obtain ⟨i,hi⟩ := hs k hlt e
    obtain ⟨T,hT,hk,ht⟩ := hi.gives_face (hc i) (hg i)
    exact ht _ (h _ hT hk)
  · intro h F hF he
    obtain ⟨x,hx⟩ := hF.1
    obtain ⟨y,hy,hy'⟩ := hF.hits hp hv (hF.2.2.subset hx) hx
    rcases hy with hy|hy
    · obtain ⟨z,hz,hg⟩ := hF.hits_grid hp (subset_union_left.trans hv) aux_poly hy hy' (one_dvd n)
      exact grid_meets hz hg
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hy
    obtain ⟨j,q,⟨T,_,_,_,ht,hq,_,hca,_⟩,hb⟩ := hl i
    rcases base_index hq hca (hr i).base ht hF hp (hc i) (hg i) ⟨y,hi,hy'⟩ with hn|⟨hk,hh⟩
    · exact hn
    · exact hh ((hb k (he ▸ hk)).trans h)
end EhrhartCaps
