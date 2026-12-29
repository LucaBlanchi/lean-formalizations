module

public import Proofs.Quad

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J : Type} {L L' : ℝ} {x x' : X → ℝ} {p q p' q' : H} {U : X → Prop}

structure Sync (L L' : ℝ) (x x' : X → ℝ) (U : X → Prop) (p q p' q' : H) : Prop
    extends MatchPair L L' p q p' q' where
  matchP : ∀ b, U b → tri (P (x b)) p q = tri (P (x' b)) p' q'

lemma Sync.flip (e : Sync L L' x x' U p q p' q') : Sync L L' x x' U q p q' p' := by
  refine ⟨e.toMatchPair.flip,fun b hb => ?_⟩
  rw [rot,rot (P (x' b)),swap,swap q' p',← rot (P (x b)),← rot (P (x' b)),e.matchP b hb]

lemma sync_self : Sync L L' x x' U p p p' p' := by
  refine ⟨⟨⟨fun h => (h rfl).elim⟩,⟨fun h => (h rfl).elim⟩,?_,by simp⟩,fun b _ => ?_⟩ <;>
    rw [rot,rot _ p',dup,dup]

def Up (p q : H) (t : ℝ) : Prop := p.x < q.x ∧ q.z - p.z = t * (q.x - p.x)

lemma Up.triP {t : ℝ} (h : Up p q t) (yp : p.y = 1) (yq : q.y = 1) (c : ℝ) :
    tri (P c) p q = sgn (t-c) := by
  rw [tri,det_P yp yq,h.2,← sub_mul,sgn_pos' (sub_pos.mpr h.1)]

lemma Up.triI {t : ℝ} (h : Up p q t) (yp : p.y = 1) (yq : q.y = 1) :
    tri I p q = .lt := by rw [tri,det_I yp yq,neg_iff]; exact sub_neg.mpr h.1

structure Slopes (L L' : ℝ) (x x' : X → ℝ) (U : X → Prop) (t t' : ℝ) : Prop where
  rng : 0 ≤ t ∧ t ≤ L
  rng' : 0 ≤ t' ∧ t' ≤ L'
  sign : ∀ b, U b → sgn (t-x b) = sgn (t'-x' b)

lemma Slopes.restrict {t t' : ℝ} (s : Slopes L L' x x' U t t') {W : X → Prop} (h : ∀ i, W i → U i) :
    Slopes L L' x x' W t t' := ⟨s.rng,s.rng',fun i hi => s.sign i (h i hi)⟩

lemma sync_up {t t' : ℝ} (yp : p.y = 1) (yq : q.y = 1) (yp' : p'.y = 1) (yq' : q'.y = 1)
    (h : Up p q t) (h' : Up p' q' t') (s : Slopes L L' x x' U t t') :
    Sync L L' x x' U p q p' q' := by
  refine ⟨⟨⟨fun _ => ⟨t,s.rng.1,s.rng.2,h.1.ne',h.2⟩⟩,
    ⟨fun _ => ⟨t',s.rng'.1,s.rng'.2,h'.1.ne',h'.2⟩⟩,?_,fun e => (h.1.ne' e).elim⟩,fun b hb => ?_⟩
  · rw [h.triI yp yq,h'.triI yp' yq']
  · rw [h.triP yp yq,h'.triP yp' yq',s.sign b hb]

lemma sync_vertical (yp : p.y = 1) (yq : q.y = 1) (yp' : p'.y = 1) (yq' : q'.y = 1)
    (e : q.x = p.x) (e' : q'.x = p'.x) (hz : p.z < q.z) (hz' : p'.z < q'.z) :
    Sync L L' x x' U p q p' q' := by
  have hh : sgn (q.z - p.z) = sgn (q'.z - p'.z) := by
    rw [pos_iff.mpr (sub_pos.mpr hz),pos_iff.mpr (sub_pos.mpr hz')]
  refine ⟨⟨⟨fun h => (h e).elim⟩,⟨fun h => (h e').elim⟩,?_,fun _ => hh⟩,fun b _ => ?_⟩
  · rw [tri,tri,det_I yp yq,det_I yp' yq',e,e',sub_self,sub_self]
  · simpa only [tri,det_P yp yq,det_P yp' yq',e,e',sub_self,mul_zero,sub_zero]

def Forbidden (s t : Side) := (s = B ∧ t = D) ∨ (s = D ∧ t = B)

structure Fit (L L' : ℝ) (x x' : X → ℝ) (U : X → Prop) (K : Side → Prop) (R : X → Prop)
    (q q' : Quad) : Prop where
  ac : K A → K C → Slopes L L' x x' U q.x q'.x
  bc : K B → K C → Slopes L L' x x' U (q.x + q.g) (q'.x + q'.g)
  ad : K A → K D → Slopes L L' x x' U q.u q'.u
  bd : K B → K D → Slopes L L' x x' (fun b => U b ∧ ¬R b) (q.u+q.h) (q'.u+q'.h)
  cd : K C → K D → (q.h = q.g ∧ q'.h = q'.g) ∨
    ∃ t t', t < q.x ∧ t' < q'.x ∧ q.h * (t-q.x) = q.g * (t-q.u) ∧
      q'.h * (t'-q'.x) = q'.g * (t'-q'.u) ∧ Slopes L L' x x' U t t'

lemma Fit.sync {q q' : Quad} {K : Side → Prop} {R : X → Prop}
    (h : Fit L L' x x' U K R q q') (a a' : Scale)
    {s t : Side} (hs : K s) (ht : K t) :
    Sync L L' x x' (fun b => U b ∧ ¬(R b ∧ Forbidden s t))
      (q.point a s) (q.point a t) (q'.point a' s) (q'.point a' t) := by
  have cd (hc : K C) (hd : K D) :
      ∀ W, (∀ b, W b → U b) → Sync L L' x x' W (q.point a C) (q.point a D)
        (q'.point a' C) (q'.point a' D) := by
    intro W hw
    rcases h.cd hc hd with ⟨e,e'⟩|⟨t,t',e,e',f,f',g⟩
    · exact sync_vertical rfl rfl rfl rfl (q.span_equal a e).1 (q'.span_equal a' e').1
        (q.span_equal a e).2 (q'.span_equal a' e').2
    exact (sync_up (q.point_y a D) (q.point_y a C) (q'.point_y a' D) (q'.point_y a' C)
      (q.span_ratio a e f) (q'.span_ratio a' e' f') (g.restrict hw)).flip
  have ba : ∀ W, Sync L L' x x' W (q.point a B) (q.point a A) (q'.point a' B) (q'.point a' A) :=
    fun _ => sync_vertical rfl rfl rfl rfl (q.span_AB a).1.symm (q'.span_AB a').1.symm
      (q.span_AB a).2 (q'.span_AB a').2
  have ac (ha : K A) (hc : K C) : ∀ W, (∀ b, W b → U b) →
      Sync L L' x x' W (q.point a A) (q.point a C) (q'.point a' A) (q'.point a' C) :=
    fun _ e => sync_up rfl rfl rfl rfl (q.span_AC a) (q'.span_AC a') ((h.ac ha hc).restrict e)
  have ad (ha : K A) (hd : K D) : ∀ W, (∀ b, W b → U b) →
      Sync L L' x x' W (q.point a A) (q.point a D) (q'.point a' A) (q'.point a' D) :=
    fun _ e => sync_up rfl rfl rfl rfl (q.span_AD a) (q'.span_AD a') ((h.ad ha hd).restrict e)
  have bc (hb : K B) (hc : K C) : ∀ W, (∀ b, W b → U b) →
      Sync L L' x x' W (q.point a B) (q.point a C) (q'.point a' B) (q'.point a' C) :=
    fun _ e => sync_up rfl rfl rfl rfl (q.span_BC a) (q'.span_BC a') ((h.bc hb hc).restrict e)
  have bd (hb : K B) (hd : K D) : ∀ W, (∀ b, W b → U b ∧ ¬R b) →
      Sync L L' x x' W (q.point a B) (q.point a D) (q'.point a' B) (q'.point a' D) :=
    fun _ e => sync_up rfl rfl rfl rfl (q.span_BD a) (q'.span_BD a') ((h.bd hb hd).restrict e)
  cases s <;> cases t
  · exact sync_self
  · exact (ba _).flip
  · exact ac hs ht _ fun _ e => e.1
  · exact ad hs ht _ fun _ e => e.1
  · exact ba _
  · exact sync_self
  · exact bc hs ht _ fun _ e => e.1
  · exact bd hs ht _ fun _ e => ⟨e.1,fun v => e.2 ⟨v,.inl ⟨rfl,rfl⟩⟩⟩
  · exact (ac ht hs _ (fun _ e => e.1)).flip
  · exact (bc ht hs _ (fun _ e => e.1)).flip
  · exact sync_self
  · exact cd hs ht _ fun _ e => e.1
  · exact (ad ht hs _ (fun _ e => e.1)).flip
  · exact (bd ht hs _ (fun _ e => ⟨e.1,fun v => e.2 ⟨v,.inr ⟨rfl,rfl⟩⟩⟩)).flip
  · exact (cd ht hs _ (fun _ e => e.1)).flip
  · exact sync_self

end Mnev
