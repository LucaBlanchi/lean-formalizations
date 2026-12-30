module

public import Proofs.Gains.Positions
import Mathlib.Tactic.Linarith

/-! No finite enumeration is needed for the gain lower bound. If a
clock instant were occupied by both r and t, choosing an instant from
p and one from q would give three distinct instants, none in the middle.
The three applications of inseparability use the path r–q–p–t. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f t x y : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v : Coord}

def margin (s : ℕ) := (24*s+1)*radius s

namespace Reps
variable (r : Reps c)

lemma span (h : u.1 ∈ r.isolated) : b.P u ≤ (r.points u).card + margin b.s := by
  refine (r.width h).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  have := c.size
  omega

lemma occupied_point (h : u.1 ∈ r.isolated) (m : margin b.s < b.M) :
    (r.points u).Nonempty := by
  have := (b.bounds _ (r.iso_axis h)).1.trans (r.span h)
  exact card_pos.mp (by omega)

lemma opposite (h : i ∈ r.isolated) (m : margin b.s < b.M) :
    Disjoint (r.points (i,2)) (r.points (i,3)) := by
  have pq : Disjoint (r.points (i,0)) (r.points (i,1)) :=
    r.disjoint h h (by simp) (Or.inr (by simp [Adj]))
  have qr : Disjoint (r.points (i,1)) (r.points (i,2)) :=
    r.disjoint h h (by simp) (Or.inr (by simp [Adj]))
  have pt : Disjoint (r.points (i,0)) (r.points (i,3)) :=
    r.disjoint h h (by simp) (Or.inr (by simp [Adj]))
  obtain ⟨x,hx⟩ := r.occupied_point (u:=(i,0)) h m
  obtain ⟨y,hy⟩ := r.occupied_point (u:=(i,1)) h m
  refine disjoint_left.mpr fun z a₀ a₁ => ?_
  have X := r.inseparable (u:=(i,1)) (v:=(i,3)) h rfl (by simp) (mem_inter.mp hx).2
    (disjoint_left.mp pq hx) (disjoint_left.mp pt hx) hy a₁
  have Y := r.inseparable (u:=(i,0)) (v:=(i,2)) h rfl (by simp) (mem_inter.mp hy).2
    (disjoint_left.mp pq.symm hy) (disjoint_left.mp qr hy) hx a₀
  have Z := r.inseparable (u:=(i,0)) (v:=(i,1)) h rfl (by simp) (mem_inter.mp a₀).2
    (disjoint_left.mp pt.symm a₁) (disjoint_left.mp qr.symm a₀) hx hy
  omega

def occupiedPair (i : ℕ) := r.points (i,2) ∪ r.points (i,3)

lemma pair_disjoint (h : i ∈ r.isolated) (g : k ∈ r.isolated) (d : i ≠ k) :
    Disjoint (r.occupiedPair i) (r.occupiedPair k) := by
  have aux (x y : Fin 4) : Disjoint (r.points (i,x)) (r.points (k,y)) :=
    r.disjoint h g (by simp [d]) (Or.inl d)
  unfold occupiedPair
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨aux _ _,aux _ _⟩,aux _ _,aux _ _⟩

lemma charge (m : margin b.s < b.M) :
    ∑ i ∈ r.isolated, (b.P (i,2) + b.P (i,3)) ≤ a.t B + r.isolated.card*(2*margin b.s) := by
  have sub : r.isolated.biUnion r.occupiedPair ⊆ range (a.t B) := by
    intro e he
    obtain ⟨i,_,h⟩ := mem_biUnion.mp he
    exact union_subset (r.points_sub _) (r.points_sub _) h
  have count := (card_le_card sub).trans_eq (card_range _)
  rw [card_biUnion (fun _ hx _ hy d => r.pair_disjoint hx hy d)] at count
  refine le_trans ?_ (Nat.add_le_add_right count _)
  rw [←smul_eq_mul,←sum_const,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [occupiedPair,card_union_of_disjoint (r.opposite hi m)]
  have := r.span (u:=(i,2)) hi
  have := r.span (u:=(i,3)) hi
  omega

end Reps

lemma Coding.charge (c : Coding b a j) {g : ℕ} (h : j ≤ 4*b.I.card+g)
    (m : margin b.s < b.M) :
    ∑ i ∈ b.I, (b.P (i,2)+b.P (i,3)) ≤ a.t B + b.I.card*(2*margin b.s) +
      (Reps.waste b.R*g+2)*(2*(b.R*b.M)) := by
  obtain ⟨r⟩ := reps c
  have good := r.charge m
  have sub := r.iso_sub.trans r.good_sub
  have sz : (b.I \ r.isolated).card ≤ Reps.waste b.R*g+2 := by
    rw [card_sdiff_of_subset sub]
    have := r.isolated_bound h
    omega
  rw [←sum_sdiff sub,add_comm]
  refine Nat.add_le_add (good.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (card_le_card sub)) _)) ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ sz)
  rw [←smul_eq_mul,←sum_const]
  refine sum_le_sum fun i hi => ?_
  have u := (mem_sdiff.mp hi).1
  have := (b.bounds (i,2) (b.incl (mem_axes.mpr u))).2
  have := (b.bounds (i,3) (b.incl (mem_axes.mpr u))).2
  omega

end ChainLengths.Gains
