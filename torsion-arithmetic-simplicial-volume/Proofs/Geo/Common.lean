module

public import Proofs.Geo.Growth

/-! The criterion for positive stable integral volume from product-cover data. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Stable

open Degree Profile Spectrum

variable {ι : Type*} {F : Family ι m} {a : ℤ} {b C : ℝ}

variable {P : (I → ℕ) → ι} {D : I → ℕ}

lemma common_lower (g : ProductDegrees F P) (v : ProductRank F P D) (t : Transfer F P)
    (h : Common D) : 1 ≤ F.volume ℤ := by
  let _ : Nonempty ι := ⟨P 0⟩
  apply le_normalized
  intro i
  rw [le_div_iff₀ (Nat.cast_pos.mpr (F.positive i)),one_mul]
  apply lower (F.generator i).1
  intro x r
  obtain ⟨d,k,e,w⟩ := t i
  obtain ⟨y,u,b⟩ := w _ r
  obtain ⟨p,hp,a⟩ := h
  have f : growth D d p = scale d := by
    rw [growth,retain,filter_true_of_mem (fun i _ => a i)]
    rfl
  have l := rank_lower v d ⟨p,hp⟩
  change (growth D d p:ℝ) ≤ _ at l
  have j := F.positive (P d)
  rw [e] at j
  have q : 0 < k := Nat.pos_of_mul_pos_right j
  rw [f,←g,e,Nat.cast_mul] at l
  exact le_of_mul_le_mul_left (l.trans ((mass_attain u).trans b)) (Nat.cast_pos.mpr q)

lemma missing (h : ¬Common D) (n : ℕ) (p : Nat.Primes) :
    growth D (fun _ => n) p * (n+1) ≤ scale (fun _ : I => n) := by
  let S := retain D p
  have t : Sᶜ.Nonempty := by
    by_contra v
    exact h ⟨p,p.property,fun i => (mem_filter.mp
      (show i ∈ S from by_contra fun a => v ⟨i,mem_compl.mpr a⟩)).2⟩
  obtain ⟨i,g⟩ := t
  have e : n+1 ≤ ∏ _j ∈ Sᶜ, (n+1) :=
    by rw [prod_const]; exact Nat.le_self_pow (ne_of_gt (card_pos.mpr ⟨i,g⟩)) _
  exact (Nat.mul_le_mul_left _ e).trans_eq (prod_mul_prod_compl S _)

lemma missing_zero (g : ProductDegrees F P) (v : ProductRank F P D)
    (c : 0 ≤ C) (u : ProductCycles F P D C) (h : ¬Common D) :
    F.volume ℤ = 0 := by
  let _ : Nonempty ι := ⟨P 0⟩
  refine le_antisymm ?_ (le_normalized _ (fun i =>
    div_nonneg (volume_nonneg (F.generator i).1) (Nat.cast_nonneg _)))
  by_contra! e
  obtain ⟨K,j,f⟩ := order_growth v c u
  obtain ⟨n,l⟩ := exists_nat_gt (K/F.volume ℤ)
  let d : I → ℕ := fun _ => n
  obtain ⟨p,_,_,w⟩ := f d
  have a : F.volume ℤ ≤ basedMass ⊥ (castTo ℤ (F.cycle (P d))) / F.degree (P d) :=
    normalized_le _ (fun i => volume_nonneg (F.generator i).1) _
  rw [cast_self,le_div_iff₀ (Nat.cast_pos.mpr (F.positive _)),g] at a
  have r : K < ((n:ℝ)+1) * F.volume ℤ := (div_lt_iff₀ e).mp (l.trans (by linarith))
  have b : (growth D d p:ℝ)*((n:ℝ)+1) ≤ scale d := by exact_mod_cast missing h n p
  have q : 0 < (growth D d p:ℝ) := by unfold growth; positivity
  have u := (mul_le_mul_of_nonneg_left b e.le).trans (a.trans w)
  nlinarith [mul_lt_mul_of_pos_right r q]

lemma stability (g : ProductDegrees F P) (v : ProductRank F P D)
    (c : 0 ≤ C) (u : ProductCycles F P D C) (t : Transfer F P) :
    0 < F.volume ℤ ↔ Common D := by
  constructor
  · intro l
    by_contra h
    rw [missing_zero g v c u h] at l
    exact l.false
  exact fun h => zero_lt_one.trans_le (common_lower g v t h)

end Stable

end CapVolume
