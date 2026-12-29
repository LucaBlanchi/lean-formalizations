module

public import Proofs.Program

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J K : Type} [LinearOrder X] [OrderBot X] [OrderTop X]
variable {W : Program X J K} {x : X → ℝ} {S : Lab X J K → Prop}

omit [LinearOrder X] [OrderBot X] [OrderTop X] in
lemma Fit.restrict {L L' : ℝ} {x x' : X → ℝ} {U T R R' : X → Prop} {V₁ V₂ : Side → Prop}
    {q q' : Quad} (h : Fit L L' x x' U V₁ R q q') (b : ∀ i, T i → U i)
    (s : ∀ i, V₂ i → V₁ i) (e : ∀ i, R i → R' i) : Fit L L' x x' T V₂ R' q q' := by
  refine ⟨fun a c => (h.ac (s _ a) (s _ c)).restrict b,
    fun j c => (h.bc (s _ j) (s _ c)).restrict b,
    fun a d => (h.ad (s _ a) (s _ d)).restrict b,
    fun j d => (h.bd (s _ j) (s _ d)).restrict (fun i r => ⟨b i r.1,mt (e i) r.2⟩),
    fun c d => ?_⟩
  rcases h.cd (s _ c) (s _ d) with h|⟨t,t',e,e',f,f',g⟩
  · exact Or.inl h
  exact Or.inr ⟨t,t',e,e',f,f',g.restrict b⟩

lemma inside_choice {u r w : ℝ} (e : u < r) (f : r < w) (o : Ordering) :
    ∃ t, u < t ∧ t < w ∧ sgn (t-r) = o := by
  cases o with
  | lt => exact ⟨(u+r)/2,by linarith,by linarith,neg_iff.mpr (by linarith)⟩
  | eq => exact ⟨r,e,f,by simp⟩
  | gt => exact ⟨(r+w)/2,by linarith,by linarith,pos_iff.mpr (by linarith)⟩

def Active (W : Program X J K) (S : Lab X J K → Prop) (k : K) :=
  S (bar (W.read k)) ∧ S (aux (testId J k) D) ∧ S (aux (testId J k) B)

def Full (W : Program X J K) (S : Lab X J K → Prop) (k : K) :=
  Active W S k ∧ S (aux (testId J k) C) ∧ S (aux (testId J k) A)

def Adapt (h : Run W x) (S : Lab X J K → Prop) (σ : K → Ordering)
    (x' : X → ℝ) (q : J ⊕ K → Quad) : Prop :=
  StrictMono x' ∧ (∀ t, 0 ≤ x' t) ∧
  (∀ i, Fit (x' ⊤) (x ⊤) x' x (fun b => S (bar b)) (fun s => S (aux i s))
      (fun b => ∃ k, testId J k = i ∧ W.read k = b) (q i) (h.blocks i)) ∧
  ∀ k, Active W S k → sgn (x' (W.read k) - ((q (.inr k)).u + (q (.inr k)).h)) = σ k

lemma Run.flex (h : Run W x) (σ : K → Ordering) (e : ∀ k, ¬Full W S k) :
    ∃ q, Adapt h S σ x q := by
  have one (k : K) :
      ∃ q, Fit (x ⊤) (x ⊤) x x (fun b => S (bar b)) (fun s => S (aux (testId J k) s))
        (fun b => ∃ l, testId J l = testId J k ∧ W.read l = b) q (h.blocks (testId J k)) ∧
        (Active W S k → sgn (x (W.read k) - (q.u + q.h)) = σ k) := by
    by_cases act : Active W S k
    · let c := W.test k
      obtain ⟨v,hv,hw,ho⟩ := inside_choice (h.mono c.us) (h.mono c.sw) (σ k).swap
      have vv : sgn (x c.s - v) = σ k := by rw [← neg_sub v,sgn_neg,ho]; simp
      have leu := h.mono.monotone c.ru
      have lrx := h.mono c.lr
      have l : ∀ t (U : X → Prop), Slopes (x ⊤) (x ⊤) x x U (x t) (x t) :=
        slopes_at h.mono h.mono h.pos h.pos
      have rng : Slopes (x ⊤) (x ⊤) x x
          (fun b => S (bar b) ∧ ¬∃ l, testId J l = testId J k ∧ W.read l = b)
          v (c.v x) := slopes_probe c h.mono h.mono h.pos h.pos hv hw (c.low h.mono)
            (h.valid k) (fun _ hb eq => hb.2 ⟨k,rfl,eq.symm⟩)
      change ∃ q, Fit _ _ _ _ _ _ _ q (c.quad h.mono) ∧
        (Active W S k → sgn (x c.s - (q.u + q.h)) = σ k)
      by_cases cub : S (aux (testId J k) C)
      · have na := fun a => e k ⟨act,cub,a⟩
        let g := x c.r - x c.l
        have gpos : 0 < g := sub_pos.mpr lrx
        have ax : x c.l < v-g := by unfold g; linarith
        let q : Quad := ⟨x c.l,v-g,g,g,gpos,gpos,ax,by linarith⟩
        refine ⟨q,⟨fun a _ => (na a).elim,fun _ _ => ?_,fun a _ => (na a).elim,
          fun _ _ => ?_,fun _ _ => .inl ⟨rfl,rfl⟩⟩,fun _ => ?_⟩
        · simp only [q,Probe.quad,g,add_sub_cancel]; exact l c.r _
        · simp only [q,sub_add_cancel]; exact rng
        · simp only [q,sub_add_cancel,vv]
      · let q : Quad := ⟨x c.l,x c.u,x c.r - x c.l,v - x c.u,sub_pos.mpr lrx,
           sub_pos.mpr hv,h.mono (c.lr.trans_le c.ru),by linarith⟩
        refine ⟨q,⟨fun _ j => (cub j).elim,fun _ j => (cub j).elim,fun _ _ => l c.u _,
          fun _ _ => ?_,fun j _ => (cub j).elim⟩,fun _ => ?_⟩
        · simp only [q,add_sub_cancel]; exact rng
        · simp only [q,add_sub_cancel,vv]
    exact ⟨h.blocks (testId J k),(h.fit h (testId J k)).restrict (fun _ _ => trivial)
      (fun _ _ => trivial) (fun _ z => z),fun a => (act a).elim⟩
  choose v hv sv using one
  refine ⟨Sum.elim (fun j => h.blocks (.inl j)) v,h.mono,h.pos,?_,sv⟩
  rintro (j|k)
  · exact (h.fit h (.inl j)).restrict (fun _ _ => trivial) (fun _ _ => trivial) (fun _ z => z)
  exact hv k

omit [OrderBot X] [OrderTop X] in
lemma Probe.replace (c : Probe X) (h : StrictMono x) {r : ℝ}
    (hu : x c.u < r) (hw : r < x c.w) :
    StrictMono (Function.update x c.s r) := by
  intro i j ij
  by_cases a : i = c.s
  · subst i
    rw [Function.update_self,Function.update_of_ne ij.ne']
    rcases c.isolate j ij.ne' with e|e
    · exact (not_lt_of_ge e (c.us.trans ij)).elim
    exact hw.trans_le (h.monotone e)
  rw [Function.update_of_ne a]
  by_cases b : j = c.s
  · subst j
    rw [Function.update_self]
    rcases c.isolate i a with e|e
    · exact (h.monotone e).trans_lt hu
    exact (not_lt_of_ge e (ij.trans c.sw)).elim
  rw [Function.update_of_ne b]
  exact h ij

omit [OrderBot X] [OrderTop X] in
lemma sparse (s : Finset (Lab X J K)) (h : s.card ≤ 6) {k : K}
    (f : Full W (fun b => b ∈ s) k) {j : J ⊕ K} {a b : Side}
    (ha : aux j a ∈ s) (hb : aux j b ∈ s) (ab : a ≠ b) : j = testId J k := by
  classical
  by_contra e
  have ne : testId J k ≠ j := Ne.symm e
  let L : Finset (Lab X J K) := {bar (W.read k),aux (testId J k) A,aux (testId J k) B,
    aux (testId J k) C,aux (testId J k) D,aux j a,aux j b}
  have eq : L.card = 7 := by
    simp [L,Finset.card_insert_of_notMem,bar,aux,ne,ab]
  have sub : L ⊆ s := by
    simp only [L,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨f.1.1,f.2.2,f.1.2.2,f.2.1,f.1.2.1,ha,hb⟩
  have := Finset.card_le_card sub
  omega

end Mnev
