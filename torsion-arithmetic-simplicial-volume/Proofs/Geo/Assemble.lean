module

public import Proofs.Geo.Assembly

/-! Combining all cost estimates and pairings over a finite product. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

variable {D : I → ℕ} {S : Finset I} {V : (I → ℕ) → SSet.{u}}
  {z : ∀ d, Chains ℤ (V d) m}

omit [Fintype I] in
lemma Assembly.pairings (h : Assembly D z S) (d : I → ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ j ≤ m, Paired p (V d) j (rate D d p S) := by
  induction h with
  | leaf i l =>
    rw [rate,prod_singleton]
    split
    · let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨j,h,q⟩ := l.2.2.2 d p (by assumption)
      exact ⟨j,h,of_rank q⟩
    let _ := vertex_exists (l.1 d)
    exact ⟨0,Nat.zero_le _,Paired.point⟩
  | node e _ _ left right =>
    obtain ⟨a,u,r⟩ := left
    obtain ⟨b,v,t⟩ := right
    rw [rate,prod_union e]
    exact ⟨a+b,Nat.add_le_add u v,r.product t⟩

omit [Fintype I] in
lemma Assembly.combinations (h : Assembly D z S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : I → ℕ) (p : ℕ), ∃ y,
      Multiple (z d) y (index D p S:ℤ) ∧ mass y ≤ C * rate D d p S := by
  induction h with
  | leaf i l =>
    obtain ⟨A,a,h⟩ := cover_cost l.2.1 l.1 (fun _ => Nat.succ_pos _)
    obtain ⟨B,b,g⟩ := fixed_cost l.2.2.1
    refine ⟨max A B,a.trans (le_max_left _ _),fun d p => ?_⟩
    rw [rate,index,prod_singleton,prod_singleton]
    split
    · obtain ⟨y,e,t⟩ := h d
      rw [Nat.cast_one]
      exact ⟨y,e,t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))⟩
    obtain ⟨y,e,t⟩ := g d
    rw [Nat.cast_one,mul_one]
    exact ⟨y,e,t.trans (le_max_right _ _)⟩
  | @node m n X Y z w S T e l r left right =>
    obtain ⟨A,a,h⟩ := left
    obtain ⟨B,b,g⟩ := right
    let W := mass (rules (m+n) m n)
    have v : 0 ≤ W := nonneg _
    refine ⟨A*(B*W),by positivity,fun d p => ?_⟩
    obtain ⟨x,q,t⟩ := h d p
    obtain ⟨y,u,s⟩ := g d p
    rw [index,rate,prod_union e,prod_union e,Nat.cast_mul,Nat.cast_mul]
    refine ⟨_,cross_multiple rfl (l.closed d) q u,?_⟩
    apply (cross_cost _ _ _).trans
    apply (mul_le_mul t (mul_le_mul_of_nonneg_right s v)
      (mul_nonneg (nonneg y) v) (mul_nonneg a (Nat.cast_nonneg _))).trans_eq
    unfold rate W
    ring

lemma rate_eq (D d : I → ℕ) (p : ℕ) : rate D d p univ = growth D d p := by
  rw [rate,growth,retain,prod_filter]

lemma index_eq (D : I → ℕ) (p : ℕ) : index D p univ = omitDegree D p := by
  have t : (retain D p)ᶜ = univ.filter (fun i => ¬p ∣ D i) := by ext;simp [retain]
  rw [index,omitDegree,t,prod_filter]
  exact prod_congr rfl fun i _ => by split_ifs <;> tauto

end External

end CapVolume
