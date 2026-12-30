module

public import Proofs.Geo.Clip

/-! Weighted and single-level lower bounds before recovering the maximal coefficients. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {a : I → ℤ} {T : J → ℕ} {b : ℕ}

lemma ProfileIneq.count (g : ProfileIneq a b T h) : b ≤ Fintype.card I := by
  let c := ∑ i, (a i).toNat
  have t := (Nat.le_add_right _ _).trans (g (c+1))
  have w : (∑ i, cutoff (c+1) (a i)) ≤ ∑ i : I, (c+1+(a i).toNat) :=
    sum_le_sum fun i _ => by unfold cutoff;omega
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at w
  have f : (c+1)*b ≤ Fintype.card I * (c+1) + c := t.trans w
  by_contra! e
  have q := Nat.mul_le_mul_right (c+1) (Nat.succ_le_of_lt e)
  rw [Nat.succ_mul] at q
  rw [mul_comm _ b] at f
  omega

lemma ProfileIneq.weighted (g : ProfileIneq a b T h) (q : ℝ) (hq : 1 ≤ q) :
    (b:ℝ) + ∑ j, (1 - (q^(T j - h))⁻¹) ≤ ∑ i, paid q (a i) := by
  let n := (univ.sup T) + univ.sup (fun i => (-(a i)).toNat)
  have hp := zero_lt_one.trans_le hq
  have e (i : I) : 0 ≤ (n:ℤ)+a i := by
    have := le_sup (f:=fun i => (-(a i)).toNat) (mem_univ i)
    unfold n;omega
  have v (j : J) : T j - h ≤ n := by
    have t := le_sup (f:=T) (mem_univ j)
    unfold n;omega
  have d := W_mono q⁻¹ (by positivity) (inv_le_one_of_one_le₀ hq) n
    (f:=fun l => (l:ℝ)*(b:ℝ)+0 + ∑ j, (↑(min l (T j-h) : ℕ):ℝ))
    (g:=fun l => ∑ i, (cutoff l (a i):ℝ))
    (b:=(b:ℝ) + ∑ _ : J, (0:ℝ)) (c:=∑ _ : I, (1:ℝ))
    (fun l => by rw [add_zero];exact_mod_cast g l)
    (by simpa using (Nat.cast_le (α:=ℝ)).mpr g.count)
  rw [W_add,W_line,W_sum q⁻¹ n (fun j l => (min l (T j-h) : ℕ)),
    W_sum q⁻¹ n (fun i l => (cutoff l (a i):ℝ))] at d
  simpa only [mul_zero,zero_add,fun i => W_cut q hp n (a i) (e i),
    fun j => W_min q hp n (T j-h) (v j)] using d

def deepCount (T : J → ℕ) (h : ℕ) := (univ.filter (fun j => h < T j)).card

lemma ProfileIneq.first (g : ProfileIneq a b T h) :
    (b:ℝ) + deepCount T h ≤ ∑ i, (cutoff 1 (a i):ℝ) := by
  have e : deepCount T h = ∑ j, min 1 (T j-h) := by
    rw [deepCount,show (univ.filter (fun j => h < T j)).card =
      ∑ _ ∈ univ.filter (fun j => h < T j), (1:ℕ) by simp,sum_filter]
    apply sum_congr rfl
    intro j _
    split <;> omega
  rw [e]
  exact_mod_cast (show b + ∑ j, min 1 (T j-h) ≤ _ by simpa only [one_mul] using g 1)

end Profile

end CapVolume
