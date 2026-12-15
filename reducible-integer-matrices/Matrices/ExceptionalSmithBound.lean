module

public import Matrices.ExceptionalSmith
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Matrices

open Matrix Module Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p a : ℕ}

lemma exceptional_scalar_factor {d : ℤ} (hp : p.Prime) (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ u : ℤ, (p:ℤ)^2 * a ∣ u * d → (p:ℤ) ∣ u) :
    d.natAbs.factorization p ≤ 1 + a.factorization p := by
  by_contra! hle
  have hh : p^(2 + a.factorization p) ∣ d.natAbs :=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hd)).mpr (by omega)
  let u := ordCompl[p] a
  have hu : p^2*a ∣ u*d.natAbs := by
    have he : p^2*a = u*p^(2+a.factorization p) := by
      rw [pow_add]
      calc
        _ = p^2 * (ordProj[p] a * u) := by rw [show ordProj[p] a * u = a from
            Nat.ordProj_mul_ordCompl_eq_self a p]
        _ = _ := by ring
    rw [he]
    exact mul_dvd_mul_left u hh
  have hz : (p:ℤ) ∣ (u:ℤ) := h u (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hu))
  exact Nat.not_dvd_ordCompl hp ha (by exact_mod_cast hz)

def ExceptionalSmithCondition (A : Matrix ι ι ℤ) (p a : ℕ) : Prop :=
  ∀ x : ι → ℤ, (∀ i, (p:ℤ)^2 * a ∣ (A *ᵥ x) i) → ∀ i, (p:ℤ) ∣ x i

omit [DecidableEq ι] in
theorem exceptional_smith_bound {A : Matrix ι ι ℤ} (hp : p.Prime) (ha : a ≠ 0)
    (h : ExceptionalSmithCondition A p a)
    {X Y : Basis ι ℤ (ι → ℤ)} {d : ι → ℤ}
    (hd : ∀ i, d i ≠ 0) (he : ∀ i, A *ᵥ X i = d i • Y i) (i : ι) :
    (d i).natAbs.factorization p ≤ 1 + a.factorization p := by
  apply exceptional_scalar_factor hp ha (hd i)
  intro u hu
  have hx : ∀ j, (p:ℤ) ∣ (u • X i) j := h _ (fun j => by
    rw [Matrix.mulVec_smul, he, smul_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left hu _)
  choose z hz using hx
  have hh : u • X i = (p:ℤ) • z := funext hz
  have hh' := congrArg (fun x => X.repr x i) hh
  simp only [map_smul, Finsupp.smul_apply, X.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hh'
  exact ⟨_,hh'⟩

theorem exceptional_det_bound {A : Matrix ι ι ℤ} (hp : p.Prime) (ha : a ≠ 0)
    (hA : A.det ≠ 0) (h : ExceptionalSmithCondition A p a) :
    A.det.natAbs.factorization p ≤ Fintype.card ι * (1+a.factorization p) := by
  obtain ⟨X,Y,d,hd,he⟩ := exceptional_smith A hA
  rw [exceptional_smith_det he, Nat.factorization_prod_apply
    (fun i _ => Int.natAbs_ne_zero.mpr (hd i))]
  simpa using sum_le_sum (s := univ) (fun i _ => exceptional_smith_bound hp ha h hd he i)

theorem exceptional_det_rank {A : Matrix ι ι ℤ} (hp : p.Prime)
    (ha : ¬p ∣ a) (hA : A.det ≠ 0) (h : ExceptionalSmithCondition A p a)
    (F : Type*) [Field F] [CharP F p] :
    A.det.natAbs.factorization p + (A.map (Int.castRingHom F)).rank = Fintype.card ι := by
  classical
  obtain ⟨X,Y,d,hd,he⟩ := exceptional_smith A hA
  have ha0 : a ≠ 0 := by intro he'; simp [he'] at ha
  have hi (i : ι) : (d i).natAbs.factorization p = if (d i:F) = 0 then 1 else 0 := by
    have hu := exceptional_smith_bound hp ha0 h hd he i
    rw [Nat.factorization_eq_zero_of_not_dvd ha] at hu
    have hh : (d i:F) = 0 ↔ p ∣ (d i).natAbs := by
      rw [CharP.intCast_eq_zero_iff F p, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    split
    · exact Nat.le_antisymm hu ((hp.dvd_iff_one_le_factorization
        (Int.natAbs_ne_zero.mpr (hd i))).mp (hh.mp (by assumption)))
    · exact Nat.factorization_eq_zero_of_not_dvd (hh.not.mp (by assumption))
  rw [exceptional_smith_det he, Nat.factorization_prod_apply
    (fun i _ => Int.natAbs_ne_zero.mpr (hd i)), exceptional_smith_rank he F]
  simp_rw [hi]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype]
  rw [Fintype.card_subtype_compl (fun i => (d i:F) = 0)]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le _)

end Matrices
