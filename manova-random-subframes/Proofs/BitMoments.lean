module

public import Proofs.Moments

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} {P : Mat ι}

theorem bit_pair (p : ℝ) (i j : ι) :
    mean p (fun b => bit p (b i)*bit p (b j)) = if i=j then bernVar p else 0 := by
  rw [ibp]
  split_ifs with h
  · subst j
    rw [show jump i (fun b => bit p (b i)) = fun _ => 1 by
      funext b; simp [jump,bit],mean_const,mul_one]; rfl
  rw [show jump i (fun b => bit p (b j)) = fun _ => 0 by
    funext b; simp [jump,Ne.symm h],mean_const,mul_zero]

theorem bit_triple (p : ℝ) (i j k : ι) (h : i ≠ j) (h' : i ≠ k) :
    mean p (fun b => bit p (b i)*(bit p (b j)*bit p (b k))) = 0 := by
  rw [ibp]
  rw [show jump i (fun b => bit p (b j)*bit p (b k)) = fun _ => 0 by
    funext b; simp [jump,h.symm,h'.symm],mean_const,mul_zero]

theorem bit_quad (p : ℝ) (i j k l : ι) (h : i ≠ j) (h' : i ≠ l) :
    mean p (fun b => bit p (b i)*(bit p (b j)*(bit p (b k)*bit p (b l)))) =
      if i=k ∧ j=l then (bernVar p)^2 else 0 := by
  rw [ibp]
  by_cases e : i=k
  · subst k
    rw [show jump i (fun b => bit p (b j)*(bit p (b i)*bit p (b l))) =
      fun b => bit p (b j)*bit p (b l) by
        funext b; simp only [jump,update_of_ne h.symm,update_of_ne h'.symm,update_self]
        rw [show bit p true = 1-p by rfl,show bit p false = -p by rfl];ring,bit_pair]
    by_cases q : j=l <;> simp [q,bernVar,pow_two]
  rw [show jump i (fun b => bit p (b j)*(bit p (b k)*bit p (b l))) = fun _ => 0 by
    funext b; simp [jump,h.symm,h'.symm,Ne.symm e],mean_const,mul_zero]
  simp [e]

theorem alternating_one (p : ℝ) (A : Mat ι) (hd : ∀ i, A i i = 0) : Alternating p A 1 = 0 := by
  simp [Alternating,trace,mask,hd,mean_const]

theorem alternating_two (p : ℝ) (A : Mat ι) (hd : ∀ i, A i i = 0) : Alternating p A 2 = 0 := by
  have he (b : Bits ι) : trace ((A * mask p b)^2) =
      ∑ i, ∑ j, (A i j*A j i)*(bit p (b i)*bit p (b j)) := by
    rw [trace,pow_two]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    simp only [mask,mul_diagonal]
    ring
  simp only [Alternating,he,mean_sum,mean_mul,bit_pair]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by by_cases h : i=j <;> simp [h,hd]

theorem alternating_three (p : ℝ) (A : Mat ι) (hd : ∀ i, A i i = 0) : Alternating p A 3 = 0 := by
  have he (b : Bits ι) : trace ((A * mask p b)^3) =
      ∑ i, ∑ j, ∑ k, (A i j*A j k*A k i)*(bit p (b i)*(bit p (b j)*bit p (b k))) := by
    rw [trace,pow_succ',pow_two]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply (M:=A * _),Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [mask,mul_diagonal]
    ring
  simp only [Alternating,he,mean_sum,mean_mul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  by_cases h : i=j
  · simp [h,hd]
  by_cases h' : i=k
  · simp [h',hd]
  rw [bit_triple p i j k h h',mul_zero]

end ManovaMoments
