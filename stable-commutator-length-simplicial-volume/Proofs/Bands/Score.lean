module
public import Proofs.Bands.Paths

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List

universe u v
variable {I : Type v} {G : Type u} [Group G] {d : ℝ} {q : Dual G}

def good (w : Word I G) := wt w = 1 ∧ 2 ≤ degree w
open Classical in
def score (q : Dual G) (d : ℝ) (w : Word I G) : ℝ :=
  if good w then -d else q (atom (wt w))

lemma rot_q (hq : QM d q) (x y : G) : q (atom (x*y)) = q (atom (y*x)) := by
  simpa [← mul_assoc] using hq.conj x (y*x)

lemma inverse_q (hq : QM d q) (x : G) : q (atom x⁻¹) = -q (atom x) := by
  simpa using hq.power x (-1)

lemma score_rot (hq : QM d q) (w t : Word I G) : score q d (w++t) = score q d (t++w) := by
  have hh : good (w++t) ↔ good (t++w) := by
    simp only [good,wt_append,degree_append,add_comm (degree w)]
    rw [mul_eq_one_comm]
  unfold score
  split_ifs <;> first | tauto | simp only [wt_append,rot_q hq (wt w) (wt t)]

lemma score_le (hd : 0 ≤ d) (hq : QM d q) (w : Word I G) :
    score q d w ≤ q (atom (wt w)) := by
  unfold score;split
  · next h => rw [h.1,hq.one]; exact neg_nonpos.mpr hd
  exact le_rfl

lemma split_score (hd : 0 ≤ d) (hq : QM d q) (a : Arrow I G) (w t : Word I G) :
    score q d w + score q d t ≤ score q d (a :: (w ++ a.rev :: t)) + d := by
  refine le_trans (add_le_add (score_le hd hq w) (score_le hd hq t)) ?_
  have h : q (atom (a.val * wt w * a.val⁻¹)) = q (atom (wt w)) := hq.conj _ _
  have e : wt (a :: (w ++ a.rev :: t)) = a.val * wt w * a.val⁻¹ * wt t := by
    simp [Arrow.rev,mul_assoc]
  unfold score;split
  · next hi =>
      have hh := hi.1
      rw [e,mul_eq_one_iff_eq_inv] at hh
      rw [hh,inverse_q hq] at h;linarith
  rw [e]
  linarith [(abs_le.mp (hq.defect (a.val * wt w * a.val⁻¹) (wt t))).2]

lemma join_score (hd : 0 ≤ d) (hq : QM d q) {a : Arrow I G} (ha : a.seam = true)
    (w t : Word I G) :
    score q d (w++t) ≤ score q d (a::w) + score q d (a.rev::t) + d := by
  have hh : q (atom (wt (w++t))) =
      q (atom (wt (a::w) * (wt t * a.val⁻¹))) := by
    rw [wt_append,wt_cons,← mul_assoc, mul_assoc a.val,hq.conj]
  have hc : q (atom (wt t * a.val⁻¹)) = q (atom (wt (a.rev::t))) := rot_q hq _ _
  have ht : wt (a.rev::t) = 1 ↔ wt t * a.val⁻¹ = 1 := by
    exact mul_eq_one_comm
  have hu := (score_le hd hq (w++t)).trans hh.le
  by_cases k : good (a::w)
  · have ak := k.1
    rw [ak,one_mul,hc] at hu
    by_cases l : good (a.rev::t)
    · have al := ht.mp l.1
      have hw := k.2
      have he := l.2
      rw [degree_cons ha] at hw
      rw [degree_cons (a := a.rev) ha] at he
      rw [wt_cons,mul_eq_one_iff_eq_inv] at ak
      rw [ak,inv_inv] at al
      have h : good (w++t) := ⟨by rw [wt_append];exact mul_eq_one_comm.mp al,by rw [degree_append];omega⟩
      simp only [score,ite_eq_left h,ite_eq_left k,ite_eq_left l];linarith
    rw [show score q d (a::w) = -d from ite_eq_left k,
      show score q d (a.rev::t) = _ from ite_eq_right l]
    linarith
  rw [show score q d (a::w) = _ from ite_eq_right k]
  by_cases l : good (a.rev::t)
  · rw [show score q d (a.rev::t) = -d from ite_eq_left l]
    rw [ht.mp l.1,mul_one] at hu
    linarith
  rw [show score q d (a.rev::t) = _ from ite_eq_right l]
  linarith [(abs_le.mp (hq.defect (wt (a::w)) (wt t * a.val⁻¹))).1]

end DiagonalAmalgam.Bands
