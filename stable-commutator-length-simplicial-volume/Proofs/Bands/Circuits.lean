module
public import Proofs.Bands.Surface

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List

universe u v
variable {I : Type v} {G : Type u} [Group G] {d : ℝ} {q : Dual G}

def traceOn (q : Dual G) (F : List (Word I G)) := sumOn (fun w => q (atom (wt w))) F
@[simp] lemma trace_cons (q : Dual G) (w : Word I G) (F : List (Word I G)) :
    traceOn q (w::F) = q (atom (wt w)) + traceOn q F := sumOn_cons _ _ _

lemma get_cycle (hq : QM d q) (F : List (Word I G)) (v : valid F)
    (a : Arrow I G) (h : a ∈ F.flatten) :
    ∃ (w : Word I G) (T : List (Word I G)), Walk a.dst w a.src ∧ valid T ∧
      F.flatten ~ a :: (w ++ T.flatten) ∧
      traceOn q F = q (atom (wt (a::w))) + traceOn q T := by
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
  unfold traceOn
  rw [sumOn_eq _ p,sumOn_cons,wt_append,rot_q hq]
  simp [mul_assoc]

omit [Group G] in
lemma determined {x y : I} (w t R : Word I G) (a : Walk x w y) (b : Walk x t y)
    (u : w ⊆ R) (v : t ⊆ R) (hn : (R.map Arrow.src).Nodup)
    (e : y ∉ R.map Arrow.src) : w = t := by
  induction w generalizing x t with
  | nil =>
    cases t with
    | nil => rfl
    | cons l t => exact (e (mem_map.mpr ⟨l,v mem_cons_self,b.1.symm.trans a⟩)).elim
  | cons k w ih =>
    cases t with
    | nil => exact (e (mem_map.mpr ⟨k,u mem_cons_self,a.1.symm.trans b⟩)).elim
    | cons l t =>
      have he := inj_on_of_nodup_map hn (u mem_cons_self) (v mem_cons_self) (a.1.symm.trans b.1)
      subst l
      rw [ih t a.2 b.2 (fun j hj => u (mem_cons_of_mem _ hj)) (fun j hj => v (mem_cons_of_mem _ hj))]

lemma trace_eq (hq : QM d q) (F T : List (Word I G)) (v : valid F) (u : valid T)
    (h : F.flatten ~ T.flatten) (hn : (F.flatten.map Arrow.src).Nodup) :
    traceOn q F = traceOn q T := by
  induction F generalizing T with
  | nil =>
    have e := h.symm.eq_nil
    clear h u
    induction T with
    | nil => rfl
    | cons w T ih =>
      rw [flatten_cons,append_eq_nil_iff] at e
      rw [trace_cons,e.1,wt_nil,hq.one,zero_add];exact ih e.2
  | cons w F ih =>
    have hv : valid F := fun l hl => v l (mem_cons_of_mem w hl)
    rw [flatten_cons] at hn h
    rw [trace_cons]
    cases w with
    | nil => rw [wt_nil,hq.one,zero_add];exact ih T hv u h hn
    | cons a w =>
      obtain ⟨t,U,hb,hu,p,e⟩ := get_cycle hq T u a (h.mem_iff.mp mem_cons_self)
      have f := (h.trans p).cons_inv
      simp only [cons_append,map_cons,nodup_cons] at hn
      have ha := (closed_cons a w).mp (v _ mem_cons_self)
      have eq := determined w t (w ++ F.flatten) ha hb (subset_append_left _ _)
        (fun j hj => f.symm.subset (mem_append_left _ hj)) hn.2 hn.1
      subst t
      rw [e,ih U hv hu ((perm_append_left_iff _).mp f)
        (by rw [map_append] at hn;exact hn.2.of_append_right)]

lemma extract (hq : QM d q) (W R : Word I G) (hw : ∀ a ∈ W, a.src = a.dst)
    (F : List (Word I G)) (v : valid F) (h : F.flatten ~ W ++ R)
    (hn : ((W ++ R).map Arrow.src).Nodup) :
    ∃ T, valid T ∧ T.flatten ~ R ∧
      traceOn q F = sumOn (fun a => q (atom a.val)) W + traceOn q T := by
  induction W generalizing F with
  | nil => exact ⟨F,v,h,by simp [sumOn]⟩
  | cons a W ih =>
    obtain ⟨w,U,hb,hu,p,e⟩ := get_cycle hq F v a (h.mem_iff.mpr mem_cons_self)
    have f := (p.symm.trans h).cons_inv
    simp only [cons_append,map_cons,nodup_cons] at hn
    have eq := determined w [] (W++R) hb (hw a mem_cons_self).symm
      (fun j hj => f.subset (mem_append_left _ hj)) (by simp) hn.2 hn.1
    subst w
    obtain ⟨T,ht,t,he⟩ := ih (fun i hi => hw i (mem_cons_of_mem _ hi)) U hu f hn.2
    exact ⟨T,ht,t,by rw [e,he,sumOn_cons,wt_cons,wt_nil,mul_one,add_assoc]⟩

end DiagonalAmalgam.Bands
