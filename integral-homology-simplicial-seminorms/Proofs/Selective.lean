module

public import Proofs.Diagonal

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {B : Type} [Group B] {n : ℕ}

theorem avoid (l : List (Fin n)) (h : l.length < n) :
    ∃ i : Fin n, i ∉ l := by
  have hh : l.toFinset.card < (univ : Finset (Fin n)).card := by
    simpa using l.toFinset_card_le.trans_lt h
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨i,by simpa using hi⟩

theorem avoid_two (l : List (Fin n)) (h : l.length + 1 < n) :
    ∃ i j : Fin n, i ∉ l ∧ j ∉ l ∧ i ≠ j := by
  obtain ⟨i,hi⟩ := avoid l (by omega)
  obtain ⟨j,hj⟩ := avoid (i::l) (by simpa using h)
  simp only [List.mem_cons,not_or] at hj
  exact ⟨i,j,hi,hj.2,Ne.symm hj.1⟩

variable {f : C B (n+3)} {i j : I} {w : Fin (n+2) → Q B} {k l : Fin (n+2)}

theorem unique_outsider (hn : 1 ≤ n) (ha : alternating f)
    (h : segment i f w k ≠ 0) (h' : inside i (face w l)) : k = l := by
  by_contra he
  obtain ⟨a,ha'⟩ := avoid [k,l] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha'
  exact outsider ha h ha'.1 (face_same h' ha'.2 he).1

theorem one_term (hn : 1 ≤ n) (ha : alternating f) (h : inside i (face w k)) :
    beta i f w = -(sign k * f (aligned i (w k) (face w k))) := by
  unfold beta
  rw [sum_eq_single k]
  · simp [segment,h]
  · intro j _ hj
    have hh : segment i f w j = 0 := by
      by_contra ne
      exact hj (unique_outsider hn ha ne h)
    rw [hh,mul_zero]
  · simp

theorem beta_nonzero (h : beta i f w ≠ 0) : ∃ k, segment i f w k ≠ 0 := by
  by_contra! h'
  exact h (by simp [beta,h'])

theorem beta_bound (hn : 1 ≤ n) (ha : alternating f) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ t, |f t| ≤ D) (i : I) (t : Fin (n+2) → Q B) : |beta i f t| ≤ D := by
  by_cases h : beta i f t = 0
  · simpa [h] using hd
  obtain ⟨k,hk⟩ := beta_nonzero h
  rw [one_term hn ha (segment_ne hk).1,abs_neg,abs_mul,abs_sign,one_mul]
  exact hb _

theorem beta_pair (hn : 1 ≤ n) (h : beta i f w ≠ 0) : ∃ a b, a ≠ b ∧ same i (w a) (w b) := by
  obtain ⟨k,hk⟩ := beta_nonzero h
  obtain ⟨a,b,ha,hb,hab⟩ := avoid_two [k] (by simp;omega)
  exact ⟨a,b,hab,face_same (segment_ne hk).1 (by simpa using ha) (by simpa using hb)⟩

theorem unique_type (hn : 1 ≤ n) (ha : alternating f) (h : beta i f w ≠ 0)
    (h' : beta j f w ≠ 0) : i = j := by
  obtain ⟨k,hk⟩ := beta_nonzero h
  obtain ⟨a,b,hab,hh⟩ := beta_pair hn h'
  exact other_equal ha hk hab hh

theorem blocks_raw {t : Fin (n+3) → Q B} {a b} (ha : alternating f)
    (h : same i (t a) (t b)) (hab : a ≠ b) (hj : j ≠ i) : raw j f t = 0 := by
  have e (k) : f (pr j k ∘ t) = 0 := by
    by_contra hn
    exact hab (ha.1 _ hn (show (pr j k ∘ t) a = (pr j k ∘ t) b from congrFun (h.2 _ hj) _))
  simp [raw,e]

theorem blocks_other {t : Fin (n+3) → Q B} {a l}
    (hn : 1 ≤ n) (ha : alternating f) (h : inside i (face t a)) (hj : j ≠ i) :
    beta j f (face t l) = 0 := by
  by_contra ne
  obtain ⟨k,hk⟩ := beta_nonzero ne
  obtain ⟨x,y,hx,hy,hxy⟩ := avoid_two [l,a] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx hy
  obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq hx.1
  obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq hy.1
  exact hj (other_equal ha hk (fun e => hxy (congrArg _ e)) (face_same h hx.2 hy.2))

end
end ZeroSeminorm.Diagonal
