module
public import Proofs.Bands.Guard

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}
variable {k l r : Bool} {z z' : PushoutI φ} {t : I}
  {S S' : ∀ i, Word I (A i)} {T T' : Bool → List I}

def sideWord (j : Bool) (a : Word I (A j)) (k : Bool) : Word I (A k) :=
  if h : j = k then h ▸ a else []

def bindRun {u v : I} {w c a : Word I (A j)}
    (hw : Walk u w y) (hc : Walk y c y) (ha : Walk y a v) (pw : 1 ≤ degree w)
    (pa : 1 ≤ degree a) : Run I A where
  side := j
  start := u
  stop := v
  arrows := w++c++a
  chain := (hw.join hc).join ha
  pos := by rw [degree_append,degree_append];omega

lemma link_paths (w b : Route I A) {u v : I} {f c g : Word I (A j)}
    (hf : Walk u f y) (hc : Walk y c y) (hg : Walk y g v)
    (pf : 1 ≤ degree f) (pg : 1 ≤ degree g)
    (h : Span φ i j x y l false z S T (w ++ [⟨j,u,y,f,hf,pf⟩]))
    (a : Span φ j k y t false r z' S' T' (⟨j,y,v,g,hg,pg⟩::b)) :
    Travels φ i k x t l r (z * PushoutI.of j (wt c) * z')
      (fun p => S p ++ sideWord j c p ++ S' p) (fun p => T p ++ T' p) := by
  let m := bindRun hf hc hg pf pg
  have pm : ready φ m := by
    intro _
    change 2 ≤ degree (f++c++g)
    rw [degree_append,degree_append];omega
  refine ⟨w++m::b,by simp,?_,good_join _ _ _ _ _ _ _ h.safe a.safe pm,?_,?_,?_⟩
  · obtain ⟨c',u',he,e⟩ := (across_append _ _ _ _ _ _).mp h.walk
    simp only [across_cons] at e
    obtain ⟨rfl,rfl,_⟩ := e
    exact he.join ⟨rfl,rfl,a.walk.2.2⟩
  · rw [← h.prod,← a.prod]
    simp only [value_cons,value_nil,value_append,mul_one]
    have he : place φ m = PushoutI.of j (wt (f++c++g)) := rfl
    rw [he,wt_append,wt_append,map_mul,map_mul]
    simp [place,mul_assoc]
  · intro p
    refine Perm.trans ?_ (((h.items p).append_right _).append (a.items p))
    have step : takeSide p m = sideWord j f p ++ sideWord j c p ++ sideWord j g p := by
      by_cases e : j=p
      · subst p;simp [m,bindRun,takeSide,sideWord]
      simp [m,bindRun,takeSide,sideWord,e]
    simp only [stock_append,stock_cons,stock_nil,step,append_nil,append_assoc]
    exact Perm.refl _
  intro p
  have he := h.turns p
  have hb := a.turns p
  simp only [tips_append,tips_cons,tips_nil] at he hb
  have hw : tips p w ~ T p := by
    rw [show (if j = p then [y] else []) = lastPort p j y from rfl] at he
    exact (perm_append_right_iff _).mp he
  rw [tips_append,append_assoc]
  rw [tips_cons]
  exact hw.append hb

lemma connect (h : Travels φ i j x y l false z S T)
    (a : Travels φ j k y t false r z' S' T') (c : Word I (A j)) (hc : Walk y c y) :
    Travels φ i k x t l r (z * PushoutI.of j (wt c) * z')
      (fun p => S p ++ sideWord j c p ++ S' p) (fun p => T p ++ T' p) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨b,hb⟩ := a
  obtain ⟨q,⟨m,u,v,f,hf,pf⟩,rfl⟩ :
      ∃ (q : Route I A) (s : Run I A), w = q ++ [s] := ⟨_,_,(dropLast_append_getLast hw.ne).symm⟩
  obtain ⟨m',u',e,he⟩ := (across_append _ _ _ _ _ _).mp hw.walk
  simp only [across_cons,across_nil] at he
  have hm : m = j := by simpa using he.2.2.1
  subst j
  have hv : v = y := he.2.2.2
  subst y
  obtain ⟨⟨j',u'',v',g,hg,pg⟩,d,rfl⟩ := ne_nil_iff_exists_cons.mp hb.ne
  have h := hb.walk.1
  have h' := hb.walk.2.1
  change m = j' at h
  change v = u'' at h'
  subst j' u''
  exact link_paths q d hf hc hg pf pg hw hb

end DiagonalAmalgam.Bands
