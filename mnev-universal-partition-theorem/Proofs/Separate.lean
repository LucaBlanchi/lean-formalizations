module

public import Proofs.Base

@[expose] public noncomputable section

namespace Mnev

structure Good (L : ℝ) (p : H) : Prop where
  y : p.y = 1
  x : 0 ≤ p.x
  z : 0 ≤ p.z
  slope : 2*L*p.x ≤ p.z

structure Sep (p q : H) : Prop where
  high : 2*q.z < p.z
  wide : 0 < p.x → 2*q.x < p.x
  angle : 0 < p.x → 0 < q.x → 2*q.x*p.z < p.x*q.z

variable {p q r p' q' r' : H} {L L' : ℝ}

lemma Sep.finite (h : Sep p q) (hp : Good L p) (hq : Good L q) {t : ℝ}
    (ht : 0 ≤ t) (hL : t ≤ L) :
    q.z - p.z - t*(q.x-p.x) < 0 := by
  nlinarith [hp.slope,mul_le_mul_of_nonneg_right hL hp.x,h.high,mul_nonneg ht hq.x]

lemma Sep.triangle (h : Sep p q) (k : Sep q r)
    (hp : Good L p) (hq : Good L q) (hr : Good L r) :
    tri p q r = if p.x = 0 then
      if q.x = 0 then if r.x = 0 then .eq else .lt else .gt else .lt := by
  have ez := h.high
  have fz := k.high
  have hz := hr.z
  rw [tri,det,hp.y,hq.y,hr.y]
  by_cases ep : p.x = 0
  · rw [ite_eq_left ep,ep]
    by_cases eq : q.x = 0
    · rw [ite_eq_left eq,eq]
      by_cases er : r.x = 0
      · simp [er]
      · rw [ite_eq_right er,neg_iff]
        nlinarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hr.x (Ne.symm er))
          (show q.z-p.z < 0 by linarith)]
    · rw [ite_eq_right eq,pos_iff]
      have hqx := lt_of_le_of_ne hq.x (Ne.symm eq)
      nlinarith [mul_pos (sub_pos.mpr (show r.x < q.x by linarith [k.wide hqx,hr.x]))
        (sub_pos.mpr (show q.z < p.z by linarith)),mul_nonneg hq.x (show 0 ≤ q.z - r.z by linarith)]
  · rw [ite_eq_right ep,neg_iff]
    have hpx := lt_of_le_of_ne hp.x (Ne.symm ep)
    have hθ : 2*q.x*p.z ≤ p.x*q.z := by
      rcases hq.x.eq_or_lt with he|he
      · rw [← he]; simpa using mul_nonneg hp.x hq.z
      · exact (h.angle hpx he).le
    nlinarith [mul_pos hpx (sub_pos.mpr fz),mul_nonneg hq.x hz,
      mul_nonneg hr.x (show 0 ≤ p.z - q.z by linarith)]

def Ray (p q : H) (t : ℝ) : Prop :=
  q.x ≠ p.x ∧ q.z - p.z = t * (q.x - p.x)

structure Paired (L : ℝ) (p q : H) : Prop where
  finite : q.x ≠ p.x → ∃ t, 0 ≤ t ∧ t ≤ L ∧ Ray p q t

lemma Paired.flip (e : Paired L p q) : Paired L q p := by
  refine ⟨fun h => ?_⟩
  obtain ⟨t,ht,hu,_,he⟩ := e.finite h.symm
  exact ⟨t,ht,hu,h,by linarith⟩

structure Flat (p : H) : Prop where
  y : p.y = 1
  x : 0 ≤ p.x
  z : 0 ≤ p.z

structure Falls (L : ℝ) (p q : H) : Prop where
  high : q.z < p.z
  tilt : q.z - p.z - L*(q.x - p.x) < 0
  wide : 0 < p.x → q.x < p.x

lemma Falls.finite (h : Falls L p q) {t : ℝ} (ht : 0 ≤ t) (hL : t ≤ L) :
    q.z - p.z - t*(q.x-p.x) < 0 := by
  rcases le_total p.x q.x with e|e
  · linarith [h.high,mul_nonneg ht (sub_nonneg.mpr e)]
  linarith [h.tilt,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hL) (sub_nonpos.mpr e)]

lemma Falls.infinity (h : Falls L p q) (hp : Flat p) (hq : Flat q)
    (h' : Falls L' p' q') (hp' : Flat p') (hq' : Flat q')
    (zp : p.x = 0 ↔ p'.x = 0) (zq : q.x = 0 ↔ q'.x = 0) :
    sgn (p.x-q.x) = sgn (p'.x-q'.x) := by
  by_cases e : p.x = 0
  · rw [e,zp.mp e]
    by_cases f : q.x = 0
    · rw [f,zq.mp f]
    · rw [neg_iff.mpr (sub_neg.mpr (lt_of_le_of_ne hq.x (Ne.symm f))),
          neg_iff.mpr (sub_neg.mpr (lt_of_le_of_ne hq'.x (Ne.symm (mt zq.mpr f))))]
  · rw [pos_iff.mpr (sub_pos.mpr (h.wide (lt_of_le_of_ne hp.x (Ne.symm e)))),
        pos_iff.mpr (sub_pos.mpr (h'.wide (lt_of_le_of_ne hp'.x (Ne.symm (mt zp.mpr e)))))]

lemma Falls.pair_far (hp : Flat p) (hq : Flat q) (hr : Flat r)
    (pair : Paired L p q)
    (xp : q.x ≠ p.x) (h : Falls L p r ∨ Falls L r p) :
    tri p q r = if r.z < p.z then sgn (q.x - p.x) else sgn (p.x - q.x) := by
  obtain ⟨t,ht,hu,_,he⟩ := pair.finite xp
  have hd : det p q r = (p.z - r.z - t*(p.x-r.x))*(q.x - p.x) := by
    rw [det,hp.y,hq.y,hr.y,show q.z = p.z + t*(q.x-p.x) by linarith]
    ring
  rw [tri,hd]
  rcases h with h|h
  · rw [ite_eq_left (by linarith [h.high,hr.z])]
    exact sgn_pos (by linarith [h.finite ht hu]) _
  · rw [ite_eq_right (by linarith [h.high,hp.z]),← neg_mul_neg, neg_sub q.x p.x]
    exact sgn_pos (neg_pos.mpr (h.finite ht hu)) _

lemma Falls.pair_across
    (hp : Flat p) (hq : Flat q) (hr : Flat r)
    (hp' : Flat p') (hq' : Flat q') (hr' : Flat r')
    (pair : Paired L p q) (pair' : Paired L' p' q')
    (h : (Falls L p r ∧ Falls L' p' r') ∨ (Falls L r p ∧ Falls L' r' p'))
    (zp : p.x = 0 ↔ p'.x = 0) (zr : r.x = 0 ↔ r'.x = 0)
    (i : tri I p q = tri I p' q')
    (v : q.x = p.x → sgn (q.z - p.z) = sgn (q'.z - p'.z)) :
    tri p q r = tri p' q' r' := by
  rw [tri,tri,det_I hp.y hq.y,det_I hp'.y hq'.y] at i
  have same : q.x = p.x ↔ q'.x = p'.x := by
    rw [eq_comm,← sub_eq_zero,← zero_iff,i,zero_iff,sub_eq_zero,eq_comm]
  by_cases x : q.x = p.x
  · have hh : sgn (p.x-r.x) = sgn (p'.x-r'.x) := by
      rcases h with h|h
      · exact h.1.infinity hp hr h.2 hp' hr' zp zr
      · rw [← neg_sub r.x p.x,← neg_sub r'.x p'.x,sgn_neg,sgn_neg,h.1.infinity hr hp h.2 hr' hp' zr zp]
    have same_mul {a b c d : ℝ} (hh : sgn a = sgn b) (hh' : sgn c = sgn d) :
        sgn (a*c) = sgn (b*d) := by
      by_cases e : a = 0
      · have : b = 0 := by rw [← zero_iff,← hh,e,sgn_zero]
        rw [e,this,zero_mul,zero_mul]
      rw [sgn_scale e hh',mul_comm a d,mul_comm b d]
      by_cases f : d = 0
      · simp [f]
      exact sgn_scale f hh
    rw [tri,tri,det,det,hp.y,hq.y,hr.y,hp'.y,hq'.y,hr'.y,x,same.mp x]
    convert (show sgn (-((p.x-r.x)*(q.z-p.z))) = sgn (-((p'.x-r'.x)*(q'.z-p'.z))) from by rw [sgn_neg,same_mul hh (v x),← sgn_neg]) using 2 <;> ring
  · have ix : sgn (q.x-p.x) = sgn (q'.x-p'.x) := by
      rw [← neg_sub p.x q.x,← neg_sub p'.x q'.x,sgn_neg,sgn_neg,i]
    rw [Falls.pair_far hp hq hr pair x (h.imp And.left And.left),
      Falls.pair_far hp' hq' hr' pair' (mt same.mpr x) (h.imp And.right And.right),ix,i]
    rcases h with h|h
    · rw [ite_eq_left (by linarith [h.1.high,hr.z]),ite_eq_left (by linarith [h.2.high,hr'.z])]
    · rw [ite_eq_right (by linarith [h.1.high,hp.z]),ite_eq_right (by linarith [h.2.high,hp'.z])]

end Mnev
