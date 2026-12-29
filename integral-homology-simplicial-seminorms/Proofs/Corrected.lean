module

public import Proofs.Signs

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {B : Type} [Group B] {n : ℕ} {f : C B (n+3)}

def piece (i : I) (f : C B (n+3)) (o : Q B) : C (Q B) (n+1) :=
  fun t => if inside i t then f (aligned i o t) else 0

theorem alt_piece (i : I) (ha : alt f) (o : Q B) : alt (piece i f o) := by
  intro t σ
  have he : inside i (t ∘ σ) ↔ inside i t := by
    constructor
    · intro h j k
      simpa using h (σ.symm j) (σ.symm k)
    · exact fun h j k => h _ _
  unfold piece
  by_cases hh : inside i t
  · rw [ite_eq_left (he.mpr hh),ite_eq_left hh]
    unfold aligned
    rw [show phase i ((t ∘ σ) 0) = phase i (t 0) from (hh _ _).1]
    exact (ha.fixed _).fixed _ (pr i false ∘ t) σ
  · simp [he,hh]

theorem alt_beta (i : I) (ha : alt f) : alt (beta i f) := by
  intro t σ
  have h := alt_sum (piece i f) (alt_piece i ha) t σ
  unfold beta
  rw [mul_neg]
  exact congrArg Neg.neg h

theorem alt_corrected (ha : alt f) : alt (corrected f) := by
  intro t σ
  have h (i : I) : raw i f (t ∘ σ) = parity σ * raw i f t := by
    unfold raw
    rw [← Function.comp_assoc,← Function.comp_assoc,ha,ha,mul_sub]
  simp only [corrected,h,fun i => (alt_beta i ha).diff t σ,← mul_sum,← mul_sub]
  ring

theorem inside_left (i : I) (g : Q B) (t : Fin n → Q B) :
    inside i (fun x => g * t x) ↔ inside i t := by
  have h (x) : phase i (g*t x) = g i false * phase i (t x) * (g i true)⁻¹ := by
    simp [phase,mul_assoc]
  simp only [inside,same,h,mul_right_cancel_iff,mul_left_cancel_iff,Pi.mul_apply]

theorem left_piece (i : I) (hi : invariant f) (o g : Q B) (t : Fin (n+1) → Q B) :
    piece i f (g*o) (fun x => g*t x) = piece i f o t := by
  have h : aligned i (g*o) (fun x => g*t x) = fun j => g i false * aligned i o t j := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases ?_ (fun u => ?_) k
    · simp only [aligned,prep_succ,prep_zero,phase,Pi.mul_apply]
      group
    · simp [aligned,pr]
  simp only [piece,inside_left,h,hi _ _]

theorem inv_beta (i : I) (hi : invariant f) : invariant (beta i f) := by
  intro g t
  apply congrArg Neg.neg
  exact sum_congr rfl fun k _ => congrArg (sign k * ·) (left_piece i hi (t k) g (face t k))

theorem inv_corrected (hi : invariant f) : invariant (corrected f) := by
  intro g t
  have h (i : I) : raw i f (fun k => g*t k) = raw i f t :=
    congrArg₂ (· - ·) (hi (g i false) (pr i false ∘ t)) (hi (g i true) (pr i true ∘ t))
  have he (i : I) : d (beta i f) (fun k => g*t k) = d (beta i f) t :=
    sum_congr rfl fun k _ => congrArg (sign k * ·) (inv_beta i hi g (face t k))
  simp only [corrected,h,he]

omit [Group B] in
theorem d_raw (i : I) (f : C B n) (t : Fin (n+1) → Q B) :
    d (raw i f) t = raw i (d f) t := by
  simp only [raw,d,mul_sub,sum_sub_distrib];rfl

theorem closed_corrected (hc : d f = 0) : d (corrected f) = 0 := by
  funext t
  change d (corrected f) t = 0
  unfold d corrected
  simp only [← mul_assoc,div_eq_mul_inv,← sum_mul]
  apply mul_eq_zero_of_left
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm, sum_comm (f := fun k i => sign k * d (beta i f) (face t k))]
  have hh (i : I) : d (raw i f) t = 0 := by rw [d_raw,hc];simp [raw]
  have he (i : I) : d (d (beta i f)) t = 0 := by rw [d_twice];rfl
  change ((∑ i, d (raw i f) t) - ∑ i, d (d (beta i f)) t) = 0
  simp [hh,he]

end
end ZeroSeminorm.Diagonal
