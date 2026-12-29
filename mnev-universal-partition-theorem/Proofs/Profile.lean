module

public import Proofs.Place

@[expose] public noncomputable section

namespace Mnev
open Side
namespace Scale

def ratio (a : Scale) := a.d / a.a

lemma pos (a : Scale) : 0 < a.a := a.dpos.trans a.dlt
lemma rpos (a : Scale) : 0 < a.ratio := div_pos a.dpos a.pos
lemma rlt (a : Scale) : a.ratio < 1 := (div_lt_iff₀ a.pos).mpr (by simpa using a.dlt)

end Scale
namespace Geometry

variable {X J : Type} [Fintype J] {L : ℝ} {a : J → Scale} {q : J → Quad}

def wide (s : Side) := ¬ (s = A ∨ s = B)
def turn (s t : Side) (d : ℝ) :=
  (wide s → d < 0) ∧ (¬ wide s → wide t → 0 < d)

def atR (q : Quad) (r z : ℝ) (s : Side) :=
  dot (z * (r*q.X s)) (z * (1+r*q.Z s))

def raw (q : J → Quad) (a : J → Scale) (i : J) := (q i).point (a i)

def incline (L : ℝ) (q : J → Quad) (a : J → Scale) (i : J) (r : ℝ) :=
  r < 1 ∧
  (∀ s, 0 < 1 + r*(q i).Z s - L*(r*(q i).X s)) ∧
  ∀ s j, height j < height i → ∀ t, wide t →
    0 < (raw q a j t).x * (1 + r*(q i).Z s) - (raw q a j t).z * (r*(q i).X s)

def elevation (L : ℝ) (q : J → Quad) (a : J → Scale) (i : J) (r z : ℝ) :=
  ∀ s j, height j < height i → ∀ t,
    (atR (q i) r z s).z < (raw q a j t).z ∧
    (atR (q i) r z s).z - (raw q a j t).z - L*((atR (q i) r z s).x - (raw q a j t).x) < 0 ∧
    (wide t → (atR (q i) r z s).x < (raw q a j t).x) ∧
    ∀ k, height k < height j → ∀ u, turn u t
      (det (raw q a k u) (raw q a j t) (atR (q i) r z s))

def accepted (L : ℝ) (q : J → Quad) (a : J → Scale) (i : J) :=
  incline L q a i (a i).ratio ∧ elevation L q a i (a i).ratio (a i).a

lemma actual (q : Quad) (a : Scale) (s : Side) : atR q a.ratio a.a s = q.point a s := by
  simp only [atR,Quad.point,Quad.atPoint,Scale.ratio,dot,H.mk.injEq,true_and]
  constructor <;> field_simp [a.pos.ne']

omit [Fintype J] in
lemma nx (q : J → Quad) (a : J → Scale) (i : J) (s : Side) :
    0 ≤ (raw q a i s).x := by
  apply mul_nonneg (a i).dpos.le
  cases s <;> simp [Quad.X,(q i).gpos.le,(q i).hpos.le]

omit [Fintype J] in
lemma px (q : J → Quad) (a : J → Scale) (i : J) (s : Side) :
    0 < (raw q a i s).x ↔ wide s := by
  rw [lt_iff_le_and_ne,and_iff_right (nx q a i s),ne_eq,eq_comm,raw,point_x,wide]

lemma angle (u : H) (q : Quad) (a : Scale) (s : Side) :
    det u (q.point a s) V < 0 ↔
      0 < u.x * (1 + a.ratio*q.Z s) - u.z * (a.ratio*q.X s) := by
  rw [← actual]
  have e : det u (atR q a.ratio a.a s) V =
      -(a.a * (u.x * (1 + a.ratio*q.Z s) - u.z * (a.ratio*q.X s))) := by
    simp only [det,V,atR,dot]; ring
  rw [e,neg_neg_iff_pos,mul_pos_iff_of_pos_left a.pos]

lemma cone (L : ℝ) (q : Quad) (a : Scale) (s : Side) :
    (q.point a s).z - L*(q.point a s).x = a.a * (1 + a.ratio*q.Z s - L*(a.ratio*q.X s)) := by
  rw [← actual]
  simp only [atR,dot]; ring

lemma positive {i : J} (h : accepted L q a i) (s : Side) (hl : 0 ≤ L) :
    0 < (raw q a i s).z ∧ 0 < (raw q a i s).z - L*(raw q a i s).x := by
  have t := mul_pos (a i).pos (h.1.2.1 s)
  rw [← cone] at t
  exact ⟨lt_of_le_of_lt (mul_nonneg hl (nx q a i s)) (sub_pos.mp t),t⟩

lemma turn_rule (p u v : H) (s t : Side)
    (ps : 0 < p.x ↔ wide s) (ut : 0 < u.x ↔ wide t)
    (hp : Flat p) (hu : Flat u) (hv : Flat v) (he : u.z < p.z) :
    (tri p u v = if p.x = 0 then
      if u.x = 0 then if v.x = 0 then .eq else .lt else .gt else .lt) ↔ turn s t (det p u v) := by
  rw [turn,← ps,← ut,tri]
  rcases hp.x.eq_or_lt with ep|ep
  · rw [← ep]
    rcases hu.x.eq_or_lt with eu|eu
    · rw [← eu]
      simp only [det,hu.y,hp.y]
      rcases hv.x.eq_or_lt with ev|ev
      · simp [← ev,← ep,← eu]
      simp [← ep,← eu,ev.ne']
      nlinarith [mul_neg_of_pos_of_neg ev (sub_neg.mpr he)]
    simp [eu,eu.ne']
  simp [ep,ep.ne']

lemma shadow_accepted [LinearOrder X] (x : X → ℝ)
    (h : Shadow level x (liftW q a) L) (i : J) : accepted L q a i := by
  refine ⟨⟨(a i).rlt,?_,?_⟩,?_⟩
  · intro s
    have e := (h.sep (some (i,s)) none (height_lt i)).tilt
    change 0 - ((q i).point (a i) s).z - L*(0 - ((q i).point (a i) s).x) < 0 at e
    apply (mul_pos_iff_of_pos_left (a i).pos).mp
    rw [← cone]; linarith
  · intro s j hj t wt
    have e := h.three (some (j,t)) (some (i,s)) none hj (height_lt i)
    rw [ite_eq_right (show (liftW q a (some (j,t))).x ≠ 0 from ((px q a j t).mpr wt).ne'),tri,neg_iff] at e
    exact (angle _ _ _ _).mp e
  intro s j hj t
  rw [actual]
  have e := h.sep (some (j,t)) (some (i,s)) hj
  refine ⟨e.high,e.tilt,fun wt => e.wide ((px q a j t).mpr wt),?_⟩
  intro k hk u
  exact (turn_rule _ _ _ u t (px q a k u) (px q a j t)
    (h.good (some (k,u))) (h.good (some (j,t))) (h.good (some (i,s)))
    (h.sep (some (k,u)) (some (j,t)) hk).high).mp (h.three (some (k,u)) (some (j,t)) (some (i,s)) hk hj)

lemma make_shadow [LinearOrder X] {x : X → ℝ} (m : StrictMono x) (lo : ∀ t, 0 ≤ x t)
    (hi : ∀ t, x t ≤ L) (hl : 0 ≤ L) (ok : ∀ i, accepted L q a i) :
    Shadow level x (liftW q a) L := by
  have f : ∀ j, Flat (liftW q a j) := by
    rintro (_|⟨j,s⟩)
    · exact ⟨rfl,le_rfl,le_rfl⟩
    exact ⟨rfl,nx q a j s,(positive (ok j) s hl).1.le⟩
  have se : ∀ i j, level i < level j → Falls L (liftW q a i) (liftW q a j) := by
    rintro (_|⟨i,s⟩) (_|⟨j,t⟩) e
    · exact (lt_irrefl _ e).elim
    · exact (lt_asymm e (height_lt j)).elim
    · obtain ⟨h,h'⟩ := positive (ok i) s hl
      refine ⟨h,?_,fun b => b⟩
      change 0 - (raw q a i s).z - L*(0 - (raw q a i s).x) < 0
      linarith
    have g := (ok j).2 t i e s
    rw [actual] at g
    exact ⟨g.1,g.2.1,fun u => g.2.2.1 ((px _ _ _ _).mp u)⟩
  refine ⟨m,lo,hi,f,se,?_⟩
  intro u v w e e'
  have uv := se u v e
  have a₀ : ∀ j, level (J := J) j ≤ Fintype.card J := by
    rintro (_|⟨j,_⟩)
    · exact le_rfl
    exact (height_lt j).le
  rcases u with _|⟨i,s⟩
  · exact (not_lt_of_ge (a₀ v) e).elim
  rcases v with _|⟨j,t⟩
  · exact (not_lt_of_ge (a₀ w) e').elim
  apply (turn_rule _ _ _ s t (px q a i s) (px q a j t) (f (some (i,s))) (f (some (j,t))) (f w) uv.high).mpr
  rcases w with _|⟨k,b⟩
  · refine ⟨fun ws => (angle _ _ _ _).mpr ((ok j).1.2.2 t i e s ws),?_⟩
    intro ws wt
    have z := (point_x (q i) (a i) s).mpr (not_not.mp ws)
    change 0 < det ((q i).point (a i) s) ((q j).point (a j) t) V
    simp only [det,V,z,zero_mul,mul_zero,sub_zero,add_zero,zero_add,mul_one]
    exact mul_pos (positive (ok i) s hl).1 ((px q a j t).mpr wt)
  have g := (ok k).2 b j e' t
  rw [actual] at g
  exact g.2.2.2 i e s

end Geometry
end Mnev
