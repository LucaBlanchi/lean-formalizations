module

public import Proofs.Parallel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A trace barrier for selecting a subset of a finite tight frame.
All inverse estimates use completing the square. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Barrier
open Finset
open scoped Classical
variable {W : Type} [Fintype W] {B G : Op W}

def tr (B : Op W) := ∑ i,inner (B (basis i)) (basis i)
def size (G : Op W) := ∑ i,inner (G (basis i)) (G (basis i))

def strictPos (B : Op W) := ∀ v,v ≠ 0 → 0 < inner (B v) v

structure Inverse (B G : Op W) : Prop where
  adj : ∀ u v,inner (B u) v = inner u (B v)
  pos : strictPos B
  right : ∀ v,B (G v) = v

theorem inverse (had : ∀ u v,inner (B u) v = inner u (B v)) (h : strictPos B) :
    ∃ G,Inverse B G := by
  have hi : Function.Injective B := by
    intro x y he
    by_contra hn
    have := h _ (sub_ne_zero.mpr hn)
    rw [map_sub,he,sub_self,zero_left] at this
    exact lt_irrefl _ this
  let e := LinearEquiv.ofBijective B ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨e.symm.toLinearMap,had,h,fun v => e.apply_symm_apply v⟩

namespace Inverse
variable (h : Inverse B G)
include h

theorem nn (v : Vec W) : 0 ≤ inner (B v) v := by
  by_cases hv : v=0
  · simp [hv]
  exact (h.pos _ hv).le

theorem symmetric (u v : Vec W) : inner (G u) v = inner u (G v) := by
  exact (congrArg (inner (G u)) (h.right v)).symm.trans
    ((h.adj _ _).symm.trans (by rw [h.right]))

theorem left (v : Vec W) : G (B v) = v := by
  apply ext_inner
  intro u
  rw [h.symmetric,h.adj,h.right]

theorem compare (u v : Vec W) : 2*inner u v - inner (B v) v ≤ inner (G u) u := by
  have e := h.nn (G u-v)
  rw [map_sub,h.right,sub_left,sub_right,sub_right,h.adj _ (G u),h.right,
    symm v u,symm u (G u)] at e
  linarith

theorem slope {H : Op W} {δ : ℝ} (k : Inverse (B - δ • LinearMap.id) H) :
    δ * size G ≤ tr H - tr G := by
  rw [tr,tr,←sum_sub_distrib,size,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e := k.compare (basis i) (G (basis i))
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,h.right,
    sub_left,scale_left,symm (basis i)] at e
  linarith

theorem ratio {a : ℝ} (ha : 0 < a) (he : tr B = Fintype.card W * a) :
    tr G ≤ a * size G := by
  let n : ℝ := Fintype.card W
  have hl : n ≤ a * tr G := by
    have e := sum_le_sum (s:=univ) (fun i _ => h.nn (a • G (basis i)-basis i))
    simp only [map_sub,map_smul,h.right,sub_left,sub_right,scale_left,scale_right,
      h.adj _ (G _),basis_norm] at e
    simp only [symm (basis _) (G _),sum_const_zero,
      sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at e
    apply le_of_mul_le_mul_left _ ha
    unfold n tr at *
    linarith
  have k := sum_le_sum (s:=univ) (fun i _ => ParityComposition.pos (a • G (basis i)-basis i))
  simp only [sub_left,sub_right,scale_left,scale_right,basis_norm,symm (basis _) (G _),
    sum_const_zero,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at k
  apply le_of_mul_le_mul_left _ ha
  unfold n tr size at *
  linarith

theorem size_pos [Nonempty W] : 0 < size G := by
  refine sum_pos (fun i _ => lt_of_le_of_ne (ParityComposition.pos _) ?_) univ_nonempty
  intro e
  have hi := h.right (basis i)
  rw [definite e.symm,map_zero] at hi
  have hh := basis_norm i
  rw [← hi,zero_left] at hh
  exact zero_ne_one hh

end Inverse
end ParityComposition.Barrier
