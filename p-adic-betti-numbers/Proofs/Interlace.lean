module

public import Proofs.DigitAt
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace PadicBetti

open Classical Finset

variable {p : ℕ} [hp : Fact p.Prime]

theorem residue_expansion (x : ℤ_[p]) (n : ℕ) :
    residue x n = ∑ i ∈ range n, digitAt x i * p^i := by
  induction n with
  | zero =>
    have h := residue_lt x 0
    simp at h ⊢
    exact h
  | succ n ih =>
    rw [sum_range_succ,← ih,add_comm (residue x n)]
    exact residue_split x (Nat.le_succ n)

/-- At each level i and for each of the D exponents, j copies of test j
contribute j if the indicated digit equals j. -/
def interlace (D m : ℕ) (u : Fin D → ℤ_[p]) (n : ℕ) :=
  ∑ i ∈ range n, ∑ t : Fin D, ∑ j ∈ range p,
    if digitAt (u t) (m+i) = j then j * p^(D*i+t.val) else 0

theorem digits_interlace (D m : ℕ) (hm : 0 < m) (x : ℤ_[p]) :
    ∃ u : Fin D → ℤ_[p], (∀ t, residue (u t) 1 = 1) ∧
      ∀ n, interlace D m u n = residue x (D*n) := by
  let f (t : Fin D) (i : ℕ) := if i=0 then 1 else if i < m then 0 else digitAt x (D*(i-m)+t.val)
  have hf (t : Fin D) (i : ℕ) : f t i < p := by
    unfold f
    split
    · exact hp.out.one_lt
    · split
      · exact hp.out.pos
      · exact digit_lt _ _
  choose u hu hv using fun t => prescribed_digits _ (hf t)
  have e (i : ℕ) (t : Fin D) :
      (∑ j ∈ range p, if digitAt (u t) (m+i) = j then j * p^(D*i+t.val) else 0) =
        digitAt x (D*i+t.val) * p^(D*i+t.val) := by
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (digit_lt _ _)), hv]
    simp [f, hm.ne', show ¬ m+i < m by omega]
  refine ⟨u,fun t => ?_,fun n => ?_⟩
  · rw [hu]; simp [dsum,f]
  · unfold interlace
    simp only [e]
    induction n with
    | zero => simp [residue_expansion]
    | succ n ih =>
      rw [sum_range_succ,ih,Nat.mul_succ,residue_expansion,residue_expansion,sum_range_add]
      exact congrArg (_ + ·) (Fin.sum_univ_eq_sum_range
        (fun j => digitAt x (D*n+j) * p^(D*n+j)) D)

theorem low_high (N : ℕ) (B C : ℤ_[p]) (hB : IsUnit B) (hC : IsUnit C) (y : ℤ_[p]) :
    ∃ (u : ℕ) (x : ℤ_[p]), u < p^N ∧ y = B * u + p^N * C * x := by
  obtain ⟨v,hv⟩ := hB.exists_right_inv
  obtain ⟨w,hw⟩ := hC.exists_right_inv
  let u := residue (v*y) N
  have he : PadicInt.toZModPow N (v*y-(u : ℤ_[p])) = 0 := by
    rw [map_sub,map_natCast]
    unfold u residue
    rw [ZMod.natCast_zmod_val,sub_self]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at he
  obtain ⟨z,hz⟩ := he
  refine ⟨u,w*B*z,residue_lt _ _,?_⟩
  calc
    y = B * ((u : ℤ_[p]) + (v*y-(u : ℤ_[p]))) := by rw [add_sub_cancel,← mul_assoc,hv,one_mul]
    _ = _ := by
      rw [hz]
      linear_combination -(p : ℤ_[p])^N * B * z * hw

theorem common_value (D m N : ℕ) (hm : 0 < m)
    (B C : ℤ_[p]) (hB : IsUnit B) (hC : IsUnit C) (z y : ℤ_[p]) :
    ∃ (u : ℕ) (w : Fin D → ℤ_[p]), u < p^N ∧ (∀ t, residue (w t) 1 = 1) ∧
      ∀ n, PadicInt.toZModPow (N+D*n) y =
        PadicInt.toZModPow (N+D*n) (z + B * (u : ℤ_[p]) + (p : ℤ_[p])^N * C * (interlace D m w n : ℤ_[p])) := by
  obtain ⟨u,x,hu,hx⟩ := low_high N B C hB hC (y-z)
  obtain ⟨w,hw,he⟩ := digits_interlace D m hm x
  refine ⟨u,w,hu,hw,fun n => ?_⟩
  rw [he,← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  have e : PadicInt.toZModPow (D*n) (x-(residue x (D*n) : ℤ_[p])) = 0 := by
    rw [map_sub,map_natCast,residue,ZMod.natCast_zmod_val,sub_self]
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at e
  obtain ⟨r,hr⟩ := e
  refine ⟨C*r,?_⟩
  rw [pow_add]
  linear_combination hx + (p : ℤ_[p])^N * C * hr

end PadicBetti
