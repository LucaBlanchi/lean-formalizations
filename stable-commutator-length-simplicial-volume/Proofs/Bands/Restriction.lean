module
public import Proofs.Bands.Circuits

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List

universe u v
variable {I : Type v} {G : Type u} [Group G] {d : ℝ} {q : Dual G}
variable {H B : Type u} [Group H] [Group B] {p : Dual H}

def arrowMap {A C : Type*} (f : A → C) (a : Arrow I A) : Arrow I C :=
  ⟨a.src,a.dst,f a.val,a.seam⟩

omit [Group G] [Group H] in
lemma map_walk {x y : I} (f : G → H) (w : Word I G) :
    Walk x (w.map (arrowMap f)) y ↔ Walk x w y := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih => simp [arrowMap,ih]

lemma map_wt (f : G →* H) (w : Word I G) : wt (w.map (arrowMap f)) = f (wt w) := by
  induction w with
  | nil => simp
  | cons a w ih => rw [map_cons,wt_cons,ih,wt_cons,map_mul];rfl

lemma restrict_trace (l : B →* G) (hl : Injective l) (U : List (Word I G)) (v : valid U)
    (R : Word I B) (h : U.flatten ~ R.map (arrowMap l)) :
    ∃ V, valid V ∧ V.flatten ~ R ∧
      traceOn q U = traceOn (q.comp (push l)) V := by
  let f := invFun l
  have he (a : Arrow I B) : arrowMap f (arrowMap l a) = a := by
    simp [arrowMap,f,leftInverse_invFun hl a.val]
  refine ⟨U.map (List.map (arrowMap f)),?_,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
    obtain ⟨i,hi⟩ := v x hx
    exact ⟨i,(map_walk f x).mpr hi⟩
  · rw [← map_flatten]
    refine (h.map _).trans ?_
    rw [map_map,show arrowMap (I := I) f ∘ arrowMap l = id from funext he,map_id]
  unfold traceOn sumOn
  rw [map_map]
  congr 1
  apply map_congr_left
  intro w hw
  simp only [Function.comp_apply,LinearMap.comp_apply,push_atom,←map_wt,map_map]
  have e : map (arrowMap l ∘ arrowMap f) w = w := by
    refine (map_congr_left (g := id) (l := w) ?_).trans ?_
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp (h.mem_iff.mp (mem_flatten.mpr ⟨_,hw,ha⟩))
      exact congrArg (arrowMap l) (he b)
    · exact map_id _
  rw [e]

def back (w : Word I B) := (w.map Arrow.rev).reverse

lemma walk_back {x y : I} {w : Word I B} (h : Walk x w y) : Walk y (back w) x := by
  induction w generalizing x with
  | nil => exact Eq.symm h
  | cons a w ih =>
    rw [back,map_cons,reverse_cons]
    exact (ih h.2).join ⟨rfl,h.1.symm⟩

lemma trace_back (hq : QM d q) (U : List (Word I G)) (v : valid U) :
    ∃ V, valid V ∧ V.flatten ~ U.flatten.map Arrow.rev ∧ traceOn q V = -traceOn q U := by
  refine ⟨U.map back,?_,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
    obtain ⟨i,hi⟩ := v x hx
    exact ⟨i,walk_back hi⟩
  · induction U with
    | nil => exact Perm.refl _
    | cons a U ih =>
      rw [map_cons,flatten_cons,flatten_cons,map_append]
      exact (reverse_perm _).append (ih (fun l hl => v l (mem_cons_of_mem _ hl)))
  induction U with
  | nil => simp [traceOn,sumOn]
  | cons w U ih =>
    have e : wt (back w) = (wt w)⁻¹ := by
      rw [wt,back,map_reverse,map_map,wt,prod_inv_reverse,map_map];rfl
    rw [map_cons,trace_cons,trace_cons,e,inverse_q hq,ih (fun l hl => v l (mem_cons_of_mem _ hl))]
    exact (neg_add _ _).symm

end DiagonalAmalgam.Bands
