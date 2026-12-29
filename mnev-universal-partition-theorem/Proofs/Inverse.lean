module

public import Proofs.Partition
public import Proofs.Extend

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J K : Type} [LinearOrder X] [OrderBot X]
variable {W : Program X J K} {x : X → ℝ} {a : J ⊕ K → Scale} {σ : K → Ordering}
variable {p : Lab X J K → H} {h : Run W x}

lemma Normal.scales (n : Normal h a σ p) (j : J ⊕ K) :
    0 < (row p j B).z ∧ (row p j B).z < (row p j A).z := by
  have b := n.matchSigns.1 (Mnev.bar ⊥) Mnev.pole (aux j B) (ordinary_pole W _ _)
  have f := n.base j ⊥ B A (.inl (by simp [Forbidden]))
  rw [n.origin,h.origin,tri,tri,det_P (n.y' _ _) (n.y' _ _),det_P rfl rfl,zero_mul,zero_mul,
    sub_zero,sub_zero] at f
  have z := ((h.blocks j).span_AB (a j)).2
  rw [pos_iff.mpr (sub_pos.mpr z),pos_iff,sub_pos] at f
  refine ⟨?_,f⟩
  rw [Signs,Signs,n.bar,n.origin,n.pole,(h.framed a).1,(h.framed a).2.1] at b
  have eq (w : H) : tri U V w = sgn w.z := by simp [U,P,V,tri,det]
  change tri U V (row p j B) = tri U V ((h.blocks j).point (a j) B) at b
  rw [eq,eq] at b
  apply pos_iff.mp
  rw [b,pos_iff]
  simp [Quad.point,Quad.atPoint,Quad.Z,dot]; linarith [(a j).dlt]

def Normal.param (n : Normal h a σ p) (j : J ⊕ K) : Scale :=
  ⟨(row p j A).z,(row p j A).z - (row p j B).z,
    sub_pos.mpr (n.scales j).2,sub_lt_self _ (n.scales j).1⟩

lemma H.same {p q : H} (e : p.x = q.x) (f : p.y = q.y) (g : p.z = q.z) : p = q := by
  cases p; cases q; simp_all

lemma Normal.identify (n : Normal h a σ p) :
    let r := n.execute.1
    r.image n.param = calibrated p := by
  let r := n.execute.1
  funext b
  rcases b with (_|b)|(_|⟨j,s⟩)
  · exact n.tip.symm
  · exact (n.bar b).symm
  · exact n.pole.symm
  change (r.blocks j).point (n.param j) s = row p j s
  have u := n.axes j A (.inl rfl)
  have v := n.axes j B (.inr rfl)
  have cd :
      (r.blocks j).point (n.param j) C = row p j C ∧
      (r.blocks j).point (n.param j) D = row p j D := by
    have common {l u₀ g₀ h₀ : ℝ} (lg : 0 < g₀) (lh : 0 < h₀)
        (e : (r.blocks j).x = l) (f : (r.blocks j).u = u₀) (l₀ : (r.blocks j).g = g₀)
        (k : (r.blocks j).h = h₀)
        (ac : (row p j C).z - (row p j A).z = l * (row p j C).x)
        (ad : (row p j D).z - (row p j A).z = u₀ * (row p j D).x)
        (gc : g₀ * (row p j C).x = (n.param j).d)
        (gd : h₀ * (row p j D).x = (n.param j).d) :
        (r.blocks j).point (n.param j) C = row p j C ∧
        (r.blocks j).point (n.param j) D = row p j D := by
      constructor
      · apply H.same _ (n.y' j C).symm _ <;>
          simp only [Quad.point,Quad.atPoint,dot,Quad.X,Quad.Z,e,l₀,← gc,
            show (n.param j).a = (row p j A).z from rfl] <;> field_simp; linarith
      · apply H.same _ (n.y' j D).symm _ <;>
          simp only [Quad.point,Quad.atPoint,dot,Quad.X,Quad.Z,f,k,← gd,
            show (n.param j).a = (row p j A).z from rfl] <;> field_simp; linarith
    rcases j with i|i
    · let c := W.rule i
      obtain ⟨_,ac,bc,ad,b0⟩ := n.links (.inl i) c.l c.r c.u rfl rfl rfl
      have bd := n.up (.inl i) c.v B D (.inr (fun _ => Or.inl (by simp [testId]))) (by
        have e : x c.v = (h.blocks (.inl i)).u + (h.blocks (.inl i)).h := (add_sub_cancel _ _).symm
        rw [e]; exact (h.blocks (.inl i)).span_BD _)
      simp only [Up,b0,sub_zero] at bd
      exact common (sub_pos.mpr (n.mono c.lr)) (sub_pos.mpr (n.mono c.uv))
        rfl rfl rfl rfl ac ad (by simp only [param]; linarith) (by simp only [param]; linarith)
    · let c := W.test i
      obtain ⟨_,ac,bc,ad,b0⟩ := n.links (.inr i) c.l c.r c.u rfl rfl rfl
      have eq := n.copy (.inr i) rfl
      exact common (sub_pos.mpr (n.mono c.lr)) (sub_pos.mpr (n.mono c.lr))
        rfl rfl rfl rfl ac ad (by simp only [param]; linarith) (by simp only [param,eq]; linarith)
  cases s with
  | A =>
    apply H.same _ (n.y' j A).symm
    · simp [Quad.point,Quad.atPoint,dot,Quad.Z,param]
    simp [Quad.point,Quad.atPoint,dot,Quad.X,u]
  | B =>
    apply H.same _ (n.y' j B).symm
    · simp [Quad.point,Quad.atPoint,dot,Quad.Z,param]
    simp [Quad.point,Quad.atPoint,dot,Quad.X,v]
  | C => exact cd.1
  | D => exact cd.2

variable [Fintype J] [Fintype K] [OrderTop X]
open Geometry

lemma normal_shadow {y : X → ℝ} {a' : J ⊕ K → Scale} {r : Run W y}
    (d : Drawing level x (liftW h.blocks a) (x ⊤))
    (e : Match W (h.image a) σ (Signs (r.image a'))) :
    Shadow level y (liftW r.blocks a') (y ⊤) := by
  let g := liftW h.blocks a
  let f := liftW r.blocks a'
  have sy (i) : (f i).y = 1 := by rcases i with _|⟨j,s⟩ <;> rfl
  have sx (i) : 0 ≤ (f i).x := by
    rcases i with _|⟨j,s⟩
    · exact le_rfl
    exact nx _ _ _ _
  have sz (i) : (f i).x = 0 ↔ (g i).x = 0 := by
    rcases i with _|⟨j,s⟩
    · rfl
    simp [f,g,liftW,point_x]
  have sep {i j : Wing (J ⊕ K)} (l : level i < level j) :
      Falls (y ⊤) (f i) (f j) := by
    have link (b : X) (ord : Ordinary W.read (testId J) (bar b) (.inr i) (.inr j)) :
        (f j).z - (f i).z - y b * ((f j).x - (f i).x) < 0 := by
      have u : tri (P (y b)) (f i) (f j) = tri (P (x b)) (g i) (g j) :=
        e.1 _ _ _ ord
      rw [tri,tri,det_P (sy i) (sy j),det_P (d.good i).y (d.good j).y] at u
      rw [← neg_iff,u]
      exact neg_iff.mpr ((d.sep i j l).finite (d.good i) (d.good j) (d.pos b) (d.cap b))
    refine ⟨?_,?_,?_⟩
    · have h₀ := link ⊥ (ordinary_bottom W _ _).rot.rot
      rw [r.origin,zero_mul,sub_zero] at h₀
      exact sub_neg.mp h₀
    · apply link
      intro k
      have n : W.read k ≠ ⊤ := ((W.test k).sw.trans_le le_top).ne
      simp [Has,bar,n]
    intro p
    have u : tri I (f i) (f j) = tri I (g i) (g j) := e.1 _ _ _ (ordinary_tip W (.inr i) (.inr j)).rot.rot
    have old := lt_of_le_of_ne (d.good i).x (Ne.symm (mt (sz i).mpr p.ne'))
    have cross := (d.shadow.sep i j l).wide old
    rw [tri,tri,det_I (sy i) (sy j),det_I (d.good i).y (d.good j).y] at u
    exact sub_pos.mp (pos_iff.mp (u.trans (pos_iff.mpr (sub_pos.mpr cross))))
  refine ⟨r.mono,r.pos,fun _ => r.mono.monotone le_top,?_,fun _ _ => sep,?_⟩
  · intro j
    refine ⟨sy _,sx _,?_⟩
    rcases j with _|⟨v,s⟩
    · exact le_rfl
    exact (sep (i := some (v,s)) (j := none) (height_lt v)).high.le
  intro i j k ij jk
  have eq : tri (f i) (f j) (f k) = tri (g i) (g j) (g k) :=
    e.1 _ _ _ (ordinary_off W i j k)
  change tri (f i) (f j) (f k) = if (f i).x = 0 then
    if (f j).x = 0 then if (f k).x = 0 then .eq else .lt else .gt else .lt
  simp only [eq,sz]
  exact d.shadow.three i j k ij jk

end Mnev
