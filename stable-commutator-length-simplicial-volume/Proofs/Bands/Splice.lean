module
public import Proofs.Bands.Score

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List

universe u v
variable {I : Type v} {G : Type u} [Group G] {d : ℝ} {q : Dual G}

lemma front (hq : QM d q) (F : List (Word I G)) (v : valid F)
    (a : Arrow I G) (h : a ∈ F.flatten) :
    ∃ (w : Word I G) (T : List (Word I G)), Walk a.dst w a.src ∧ valid T ∧
      F.flatten ~ a :: (w ++ T.flatten) ∧
      sumOn (score q d) F = score q d (a::w) + sumOn (score q d) T := by
  obtain ⟨l,hl,e⟩ := mem_flatten.mp h
  obtain ⟨x,y,rfl⟩ := mem_iff_append.mp e
  obtain ⟨U,V,rfl⟩ := mem_iff_append.mp hl
  have p := @perm_middle _ (x++a::y) U V
  have hv : valid ((x++a::y)::(U++V)) := fun i hi => v i (p.mem_iff.mpr hi)
  refine ⟨y++x,U++V,?_,fun i hi => hv i (mem_cons_of_mem _ hi),?_,?_⟩
  · exact (closed_cons _ _).mp ((closed_rot _ _).mp (hv _ mem_cons_self))
  · refine p.flatten.trans ?_
    rw [flatten_cons]
    exact (perm_append_comm.append_right _)
  rw [sumOn_eq _ p,sumOn_cons,score_rot hq x]
  rfl

lemma splice (hd : 0 ≤ d) (hq : QM d q) (F : List (Word I G)) (v : valid F)
    (a : Arrow I G) (ha : a.seam = true) (R : Word I G)
    (hp : F.flatten ~ a :: a.rev :: R) :
    ∃ T : List (Word I G), valid T ∧ T.flatten ~ R ∧
       sumOn (score q d) T ≤ sumOn (score q d) F + d := by
  obtain ⟨w,T,hw,ht,e,he⟩ := front hq F v a (hp.mem_iff.mpr mem_cons_self)
  have f := (e.symm.trans hp).cons_inv
  rcases mem_append.mp (f.mem_iff.mpr mem_cons_self) with h|h
  · obtain ⟨x,y,rfl⟩ := mem_iff_append.mp h
    obtain ⟨z,hx,hy⟩ := (walk_append _ _ _ _).mp hw
    obtain ⟨rfl,hy2⟩ := (walk_cons _ _ _ _).mp hy
    refine ⟨x::y::T,?_,?_,?_⟩
    · intro l hl
      simp only [mem_cons] at hl
      rcases hl with rfl|rfl|hl
      · exact ⟨_,hx⟩
      · exact ⟨a.src,hy2⟩
      exact ht _ hl
    · rw [flatten_cons,flatten_cons]
      rw [append_assoc,cons_append] at f
      exact (perm_middle.symm.trans f).cons_inv
    rw [he,sumOn_cons,sumOn_cons]
    linarith [split_score hd hq a x y]
  obtain ⟨t,U,hg,hu,b,hb⟩ := front hq T ht _ h
  refine ⟨(w++t)::U,?_,?_,?_⟩
  · intro l hl
    rcases mem_cons.mp hl with rfl|hl
    · exact ⟨_,hw.join hg⟩
    exact hu _ hl
  · rw [flatten_cons,append_assoc]
    exact (((b.append_left w).trans perm_middle).symm.trans f).cons_inv
  rw [he,hb,sumOn_cons]
  linarith [join_score hd hq ha w t]

end DiagonalAmalgam.Bands
