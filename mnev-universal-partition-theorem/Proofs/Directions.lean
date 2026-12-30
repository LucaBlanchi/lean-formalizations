module

public import Proofs.Table
public import Proofs.Program

@[expose] public noncomputable section

namespace Mnev.Table
variable {X J K : Type} [LinearOrder X] {x : X → ℝ} {p q r : H} {L : ℝ} {e : Edge X K}

def Edge.flip : Edge X K → Edge X K
  | .vertical dz => .vertical dz.swap
  | .slope dx i k => .slope dx.swap i k

def Unmarked (b : Option X) : Edge X K → Prop
  | .vertical _ => True
  | .slope _ i k => k = none ∨ b ≠ some i

def Direction (L : ℝ) (x : X → ℝ) (p q : H) : Edge X K → Prop
  | .vertical dz => q.x = p.x ∧ dz = sgn (q.z - p.z)
  | .slope dx i k => ∃ t, 0 ≤ t ∧ t ≤ L ∧ Ray p q t ∧ dx = sgn (q.x - p.x) ∧
      ∀ b, k = none ∨ b ≠ i → sgn (t - x b) = sgn (x i - x b)

omit [LinearOrder X] in
lemma Direction.flip (h : Direction L x p q e) : Direction L x q p e.flip := by
  cases e with
  | vertical dz =>
    obtain ⟨eq,rfl⟩ := h
    exact ⟨eq.symm,by rw [← sgn_neg,neg_sub]⟩
  | slope dx i k =>
    obtain ⟨t,a,b,⟨ne,d⟩,rfl,f⟩ := h
    exact ⟨t,a,b,⟨ne.symm,by linarith⟩,by rw [← sgn_neg,neg_sub],f⟩

lemma compare_eq (h : StrictMono x) (i j) : compareBase i j = sgn (x i - x j) := by
  unfold compareBase
  split_ifs with a b
  · exact (neg_iff.mpr (sub_neg.mpr (h a))).symm
  · simp [b]
  exact (pos_iff.mpr (sub_pos.mpr (h (lt_of_le_of_ne (le_of_not_gt a) (Ne.symm b))))).symm

lemma act_sgn (a b : ℝ) : act (sgn a) (sgn b) = sgn (a*b) := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · rw [neg_iff.mpr h,← neg_mul_neg,sgn_pos (neg_pos.mpr h),sgn_neg]; rfl
  · simp [act]
  rw [pos_iff.mpr h,sgn_pos h]; rfl

lemma Direction.base (h : Direction L x p q e) (mono : StrictMono x)
    (yp : p.y = 1) (yq : q.y = 1) (σ : K → Ordering) (b : Option X) (u : Unmarked b e) :
    cross σ b e = tri (horiz x b) p q := by
  cases e with
  | vertical dz =>
    obtain ⟨eq,rfl⟩ := h
    cases b with
    | none => simp [cross,tri,horiz,det_I yp yq,eq]
    | some j => simp [cross,tri,horiz,det_P yp yq,eq]
  | slope dx i k =>
    obtain ⟨t,_,_,⟨_,d⟩,rfl,f⟩ := h
    cases b with
    | none =>
      change (sgn (q.x-p.x)).swap = _
      rw [horiz,tri,det_I yp yq,← sgn_neg,neg_sub]
    | some j =>
      have free : k = none ∨ j ≠ i := by simpa [Unmarked] using u
      have hh : hit σ i k j = sgn (x i - x j) := by
        by_cases eq : i = j
        · subst j
          simp [hit,free.resolve_right (not_not.mpr rfl)]
        simp [hit,eq,compare_eq mono]
      rw [cross,hh,← f j free,act_sgn,horiz,tri,det_P yp yq,d]
      congr 1
      ring

omit [LinearOrder X] in
lemma apart_eq {a b : Vertex X K} (hp : Flat p) (hq : Flat q) (fall : Falls L p q)
    (ap : axial a = true ↔ p.x = 0) (aq : axial b = true ↔ q.x = 0) :
    apart a b = sgn (p.x-q.x) := by
  simp only [apart,ap,aq]
  split_ifs with h k
  · simp [h,k]
  · rw [h,neg_iff.mpr (sub_neg.mpr (lt_of_le_of_ne hq.x (Ne.symm k)))]
  exact (pos_iff.mpr (sub_pos.mpr (fall.wide (lt_of_le_of_ne hp.x (Ne.symm h))))).symm

omit [LinearOrder X] in
lemma Direction.third {a b c : Vertex X K} (h : Direction L x p q (a.edge b.side))
    (hp : Flat p) (hq : Flat q) (hr : Flat r)
    (ap : axial a = true ↔ p.x = 0) (ar : axial c = true ↔ r.x = 0)
    (fall : (a.rank < c.rank ∧ Falls L p r) ∨ (c.rank < a.rank ∧ Falls L r p)) :
    paired a b c = tri p q r := by
  unfold paired
  cases e : a.edge b.side with
  | vertical dz =>
    rw [e] at h
    obtain ⟨eq,rfl⟩ := h
    have d : det p q r = (q.z-p.z)*(r.x-p.x) := by rw [det,hp.y,hq.y,hr.y,eq]; ring
    have f : (if a.rank < c.rank then (apart a c).swap else apart c a) = sgn (r.x-p.x) := by
      rcases fall with ⟨t,u⟩|⟨t,u⟩
      · rw [ite_eq_left t,apart_eq hp hr u ap ar,← sgn_neg,neg_sub]
      rw [ite_eq_right t.not_gt,apart_eq hr hp u ar ap]
    simp only [f,act_sgn,tri,d]
  | slope dx i k =>
    rw [e] at h
    obtain ⟨t,lo,hi,ray,rfl,_⟩ := h
    rw [Falls.pair_far hp hq hr ⟨fun _ => ⟨t,lo,hi,ray⟩⟩ ray.1 (fall.imp And.right And.right)]
    rcases fall with ⟨lt,u⟩|⟨lt,u⟩
    · simp [lt,u.high]
    simp [lt.not_gt,u.high.not_gt,← sgn_neg,neg_sub]

end Mnev.Table
