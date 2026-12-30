module

public import Proofs.Top.Active

/-! Below its top degree a punctured coordinate block has trivial reduced homology. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine

variable {a : Idx n} {J : Finset (Axis n)} {i j : Axis n} {r : ℝ} {x : Space n}

lemma stretch {s r b : ℝ} (p : 0 ≤ s) (h : s ≤ 1) (u : r ≠ 0)
    (t : 0 < r*b) : 0 < r*((1-s)*b+s*r) := by
  rw [mul_add,mul_left_comm r (1-s),mul_left_comm r s]
  have z := mul_nonneg (sub_nonneg.mpr h) t.le
  rcases p.eq_or_lt with q|q
  · rw [←q];simpa
  exact add_pos_of_nonneg_of_pos z (mul_pos q (mul_self_pos.mpr u))

def contract_side (p : ∀ j ∈ J, j.1 ≠ a) (l : i.1 ≠ a) (u : i ∉ J)
    (r : ℝ) (hr : r ≠ 0) : Contraction (side a J i r) := by
  let z := stick i r
  let f (s : I × Space n) (k : Idx n) := blend s.1 (read a s.2 k) (z k)
  have hc : ContinuousOn f (Set.univ ×ˢ side a J i r) := by
    apply continuousOn_pi.mpr
    intro k
    have d : ContinuousOn (fun s : I × Space n => read a s.2 k) (Set.univ ×ˢ side a J i r) :=
      (continuous_read _ _).comp continuous_snd.continuousOn (fun _ q => q.2.1)
    have t : ContinuousOn (fun s : I × Space n => s.1.val) (Set.univ ×ˢ side a J i r) :=
      (continuous_subtype_val.comp continuous_fst).continuousOn
    unfold f blend
    exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub t)).mul d).add
      ((Complex.continuous_ofReal.comp_continuousOn t).mul continuousOn_const)
  refine ⟨param a z,fun s => param a (f s),(continuous_param a).comp_continuousOn hc,?_,?_,?_⟩
  · intro t x hx
    refine ⟨param_chart _ _,?_⟩
    have e (k : Axis n) (h : k.1 ≠ a) : scalar k (read a (param a (f (t,x)))) =
        (1-t.val)*scalar k (read a x)+t.val*(if k=i then r else 0) := by
      rw [scalar_param h]
      exact (scalar_blend _ _ _ z).trans (by rw [show z = stick i r from rfl,scalar_stick])
    by_cases q : t.val = 1
    · right
      rw [e i l,q]
      simpa using mul_self_pos.mpr hr
    rcases hx.2 with ⟨j,hj,g⟩|b
    · left
      refine ⟨j,hj,?_⟩
      have ne : j ≠ i := by rintro rfl;exact u hj
      rw [e j (p j hj),ite_eq_right ne,mul_zero,add_zero]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm q)) g
    right
    rw [e i l,ite_eq_left rfl]
    exact stretch t.property.1 t.property.2 hr b
  · intro x hx
    dsimp [f]
    simpa using param_read hx.1
  intro x _
  simp [f]

theorem active_below (p : ∀ j ∈ J, j.1 ≠ a) (h : m+2 ≤ J.card) :
    Acyclic (active a J) m := by
  induction J using Finset.induction_on generalizing m with
  | empty => simp at h
  | @insert i J l ih =>
    rw [card_insert_of_notMem l] at h
    have q := p i (mem_insert_self _ _)
    have t (j) (hj : j ∈ J) := p j (mem_insert_of_mem hj)
    let A := contract_side t q l 1 one_ne_zero
    let B := contract_side t q l (-1) (by norm_num)
    have g := open_cover (side_open a J i 1) (side_open a J i (-1))
    rw [←side_union]
    cases m with
    | zero =>
      have u := active_nonempty a t (card_pos.mp (by omega))
      rw [←side_inter a J i] at u
      exact Reduces.connected Set.subset_union_right (reduce_zero g (A.acyclic 0) u) (B.acyclic _)
    | succ m =>
      have f := ih t (m:=m) (by omega)
      rw [←side_inter a J i] at f
      exact (reduce_step g A.high f).high Set.subset_union_right B.high

end Affine

end CapVolume.Top
