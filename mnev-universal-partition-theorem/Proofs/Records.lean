module

public import Proofs.Directions

@[expose] public noncomputable section

namespace Mnev.Table
variable {X J K : Type} [LinearOrder X] {n : J → ℕ} {x : X → ℝ} {p : J → H} {L : ℝ}
    {v : J → Vertex X K}

structure Describes (v : J → Vertex X K) (n : J → ℕ) (x : X → ℝ) (p : J → H) (L : ℝ) : Prop where
  ranks : ∀ i, (v i).rank = n i
  axial_iff : ∀ i, axial (v i) = true ↔ (p i).x = 0
  inner : ∀ i j k, n i = n j → n j = n k →
    (v i).inner (v j).side (v k).side = tri (p i) (p j) (p k)
  edge : ∀ i j, n i = n j → Direction L x (p i) (p j) ((v i).edge (v j).side)

lemma Describes.off_eq (d : Shadow n x p L) (h : Describes v n x p L) (i j k : J) :
    off (v i) (v j) (v k) = tri (p i) (p j) (p k) := by
  have asc {a b c} (ab : n a < n b) (bc : n b < n c) :
      ordered (v a) (v b) (v c) = tri (p a) (p b) (p c) := by
    simp only [ordered,h.axial_iff,d.three a b c ab bc]
  have duo {a b c} (ab : n a = n b) (ac : n a ≠ n c) :
      paired (v a) (v b) (v c) = tri (p a) (p b) (p c) := by
    apply (h.edge a b ab).third (d.good a) (d.good b) (d.good c) (h.axial_iff a) (h.axial_iff c)
    rw [h.ranks,h.ranks]
    exact ac.lt_or_gt.imp (fun t => ⟨t,d.sep _ _ t⟩) (fun t => ⟨t,d.sep _ _ t⟩)
  simp only [off,h.ranks]
  by_cases ij : n i = n j
  · rw [ite_eq_left ij]
    by_cases jk : n j = n k
    · rw [ite_eq_left jk,h.inner i j k ij jk]
    rw [ite_eq_right jk,duo ij (ij ▸ jk)]
  rw [ite_eq_right ij]
  by_cases jk : n j = n k
  · rw [ite_eq_left jk,duo jk (Ne.symm ij),rot (p i)]
  rw [ite_eq_right jk]
  by_cases ki : n k = n i
  · rw [ite_eq_left ki,duo ki (Ne.symm jk),← rot (p k)]
  rw [ite_eq_right ki]
  rcases Ne.lt_or_gt ij with a|a <;> rcases Ne.lt_or_gt jk with b|b <;> rcases Ne.lt_or_gt ki with c|c
  · omega
  · rw [ite_eq_left a,ite_eq_left b,asc a b]
  · rw [ite_eq_left a,ite_eq_right b.not_gt,ite_eq_left c,asc c a,← rot (p k)]
  · rw [ite_eq_left a,ite_eq_right b.not_gt,ite_eq_right c.not_gt,asc c b,
      rot (p i) (p j),swap (p j) (p k),← rot (p i)]
  · rw [ite_eq_right a.not_gt,ite_eq_right b.not_gt,ite_eq_left c,asc b c,rot (p i)]
  · rw [ite_eq_right a.not_gt,ite_eq_right b.not_gt,ite_eq_right c.not_gt,asc a c,swap (p i)]
  · rw [ite_eq_right a.not_gt,ite_eq_left b,asc b a,rot (p i) (p j),swap (p j) (p k)]
  · omega

lemma Describes.one_eq (d : Shadow n x p L) (h : Describes v n x p L)
    (σ : K → Ordering) (b : Option X) (i j : J)
    (safe : n i = n j → Unmarked b ((v i).edge (v j).side)) :
    one σ b (v i) (v j) = tri (horiz x b) (p i) (p j) := by
  simp only [one,h.ranks]
  have mix {a c} (s : n a < n c) :
      (if b.isSome then Ordering.lt else apart (v a) (v c)) = tri (horiz x b) (p a) (p c) := by
    cases b with
    | none =>
      exact (apart_eq (d.good a) (d.good c) (d.sep a c s) (h.axial_iff a) (h.axial_iff c)).trans
        (congrArg sgn (det_I (d.good a).y (d.good c).y).symm)
    | some t =>
      rw [horiz,tri,det_P (d.good a).y (d.good c).y,neg_iff.mpr ((d.sep a c s).finite (d.pos t) (d.cap t))]
      rfl
  rcases lt_trichotomy (n i) (n j) with lt|eq|gt
  · rw [ite_eq_right lt.ne,ite_eq_left lt,mix lt]
  · rw [ite_eq_left eq]
    exact (h.edge i j eq).base d.ord (d.good i).y (d.good j).y σ b (safe eq)
  rw [ite_eq_right gt.ne',ite_eq_right gt.not_gt,rot,swap,← rot (horiz x b),← mix gt]
  cases b <;> rfl

lemma two_eq (d : Shadow n x p L) (a b : Option X) (i : J) :
    two a b = tri (horiz x a) (p i) (horiz x b) := by
  cases a <;> cases b
  · simp [two,horiz,tri,det,I]
  · simp [two,horiz,tri,det,I,P,(d.good i).y]; symm; simp
  · simp [two,horiz,tri,det,I,P,(d.good i).y]; symm; simp
  simp only [two,horiz,angle_base (d.good i).y,compare_eq d.ord]

end Mnev.Table
