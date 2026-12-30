module
public import Proofs.Bands.Restriction

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List

universe u v
variable {I : Type v} {G : Type u} [Group G] {d : ℝ} {q : Dual G}
variable {H B : Type u} [Group H] [Group B] {p : Dual H}

def rest (W : Word I G) (l : B →* G) (R : Word I B) := W ++ R.map (arrowMap l)

lemma remnant (hd : 0 ≤ d) (hq : QM d q) (l : B →* G) (hl : Injective l)
    (F : List (Word I G)) (v : Disks F) (L W : Word I G) (R : Word I B)
    (s : ∀ a ∈ L, a.seam = true) (t : ∀ a ∈ W, a.seam = false ∧ a.src = a.dst)
    (e : ∀ a ∈ R, a.seam = false)
    (hp : F.flatten ~ twice L ++ rest W l R) (hn : ((rest W l R).map Arrow.src).Nodup) :
    ∃ V, valid V ∧ V.flatten ~ R ∧
      sumOn (fun a => q (atom a.val)) W + traceOn (q.comp (push l)) V ≤
        ((L.length:ℝ) - F.length) * d := by
  have hh : ∀ a ∈ rest W l R, a.seam = false := by
    intro a ha
    rcases mem_append.mp ha with h|h
    · exact (t _ h).1
    obtain ⟨b,hb,rfl⟩ := mem_map.mp h
    exact e _ hb
  obtain ⟨T,ht,pt,b⟩ := surface hd hq L _ F v s hh hp
  obtain ⟨U,hu,pu,a⟩ := extract hq W _ (fun x hx => (t _ hx).2) T ht pt hn
  obtain ⟨V,hv,pv,g⟩ := restrict_trace (q := q) l hl U hu R pu
  change traceOn q T ≤ _ at b
  rw [a,g] at b
  exact ⟨V,hv,pv,b⟩

lemma matching (hq : QM d q) (l : B →* G) (r : B →* H) (he : q.comp (push l) = p.comp (push r))
    (R : Word I B) (U V : List (Word I B)) (hu : valid U) (hv : valid V)
    (a : U.flatten ~ R) (b : V.flatten ~ R.map Arrow.rev)
    (hn : (R.map Arrow.src).Nodup) :
    traceOn (q.comp (push l)) U = - traceOn (p.comp (push r)) V := by
  obtain ⟨T,ht,pt,e⟩ := trace_back (hq.pull l) V hv
  have h : T.flatten ~ R := by
    refine pt.trans ((b.map _).trans ?_)
    rw [map_map,show Arrow.rev (G := B) (I := I) ∘ Arrow.rev = id from funext Arrow.rev_rev,map_id]
  rw [trace_eq (hq.pull l) U T hu ht (a.trans h.symm) ((a.symm.map _).nodup hn),e,he]

end DiagonalAmalgam.Bands
