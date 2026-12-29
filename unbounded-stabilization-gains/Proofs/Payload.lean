module

public import Proofs.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A payload identifies the source block and its lag. With a fixed header,
translate each possible lag interval by the accumulated mesh errors from
the later boundaries. Translated intervals are disjoint. -/
@[expose] public section
namespace ChainLengths.Trace
open Finset
open scoped Classical

variable {B i j a b p v W : ℕ} (tr : Trace B)

noncomputable def mesh (W i : ℕ) := W / tr.w W (tr.bucket W i) + 1
noncomputable def region (W p v : ℕ) :=
  (crowd (tr.bucket W) B (tr.bucket W p)).filter (fun j => v < j)
noncomputable def pad (W p v : ℕ) :=
  ∑ j ∈ tr.region W p v, (tr.mesh W p + tr.mesh W j)
noncomputable def payload (W i : ℕ) :=
  if tr.q i < W then tr.q i + tr.pad W (tr.u i+1) (tr.v i) + 1 else 0

theorem mesh_bound {S : Finset ℕ} (h : S ⊆ crowd (tr.bucket W) B (tr.bucket W p)) :
    S.card * tr.mesh W p ≤ W + (B+1) := by
  rw [mesh,mul_add,mul_one]
  refine Nat.add_le_add ?_ ?_
  · exact (Nat.mul_le_mul_right _ ((card_le_card h).trans (Nat.le_succ _))).trans
      (Nat.mul_div_le _ _)
  simpa only [card_range] using card_le_card (h.trans (filter_subset _ _))

theorem mesh_slice (a W p v : ℕ) :
    ∑ j ∈ (tr.region W p v).filter (fun j => tr.bucket W j = a), tr.mesh W j ≤ W+(B+1) := by
  let S := (tr.region W p v).filter (fun j => tr.bucket W j = a)
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h
    have e : tr.bucket W i = a := (mem_filter.mp hi).2
    have eq (j : ℕ) (hj : j ∈ S) : tr.bucket W i = tr.bucket W j :=
      e.trans (mem_filter.mp hj).2.symm
    rw [sum_congr (s₂:=S) rfl (g:=fun _ => tr.mesh W i)
      (fun j hj => by rw [mesh,mesh,eq j hj]),sum_const,smul_eq_mul]
    apply tr.mesh_bound
    intro j hj
    have hh := (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).1
    exact mem_filter.mpr ⟨hh,by simp [Function.comp_apply,Near,eq j hj]⟩
  change ∑ j ∈ S, tr.mesh W j ≤ _
  simp [not_nonempty_iff_eq_empty.mp h]

theorem pad_le (W p v : ℕ) : tr.pad W p v ≤ 4*(W+(B+1)) := by
  rw [pad,sum_add_distrib,sum_const,smul_eq_mul]
  have h := tr.mesh_bound (W:=W) (p:=p) (S:=tr.region W p v) (filter_subset _ _)
  let a := tr.bucket W p
  have aux : ∑ j ∈ tr.region W p v, tr.mesh W j ≤ 3*(W+(B+1)) := by
    have t := Nat.add_le_add (Nat.add_le_add (tr.mesh_slice (a-1) W p v)
      (tr.mesh_slice a W p v)) (tr.mesh_slice (a+1) W p v)
    simp only [sum_filter,← sum_add_distrib] at t
    refine le_trans (sum_le_sum ?_) (t.trans (by omega))
    intro j hj
    have hh : Near a (tr.bucket W j) := (mem_filter.mp (mem_filter.mp hj).1).2
    unfold Near at hh
    split_ifs <;> omega
  omega

theorem payload_lt (hp : 0 < W) (hb : B+1 ≤ W) (i : ℕ) : tr.payload W i < 16*W := by
  have := tr.pad_le W (tr.u i+1) (tr.v i)
  unfold payload
  split <;> omega

theorem pad_gap (hv : a < j) (hj : j ≤ b)
    (hm : j ∈ crowd (tr.bucket W) B (tr.bucket W p)) :
    tr.pad W p b + (tr.mesh W p + tr.mesh W j) ≤ tr.pad W p a := by
  have h : insert j (tr.region W p b) ⊆ tr.region W p a := by
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · exact mem_filter.mpr ⟨hm,hv⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1,by have := (mem_filter.mp hl).2;omega⟩
  have hn : j ∉ tr.region W p b := fun he => (not_lt.mpr hj) (mem_filter.mp he).2
  rw [add_comm,pad,← sum_insert (f:=fun i => tr.mesh W p + tr.mesh W i) hn]
  exact sum_le_sum_of_subset h

variable {tr} {tr' : Trace B}

structure Shared (tr tr' : Trace B) (W : ℕ) : Prop where
  buckets : ∀ i ≤ B, tr.bucket W i = tr'.bucket W i
  weights : tr.w W = tr'.w W
  cells : ∀ i ≤ B, tr.cell W i = tr'.cell W i

theorem shared_of_eq (hp : 0 < W) (he : tr.header W = tr'.header W) : Shared tr tr' W := by
  obtain ⟨h,h'⟩ := split_code (tr.bucket_code hp) (tr'.bucket_code hp) he
  have buckets (i) (hi : i ≤ B) := ordered_inj (fun _ _ l _ => tr.bucket_mono W l)
    (fun _ _ l _ => tr'.bucket_mono W l) h i (by omega)
  have weights : tr.w W = tr'.w W := by
    funext a
    unfold w weight
    have e : crowd (tr.bucket W) B a = crowd (tr'.bucket W) B a :=
      filter_congr fun j hj => by simp only [Function.comp_apply,
        buckets j (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [e]
  refine ⟨buckets,weights,?_⟩
  intro i hi
  have e := ordered_inj (fun _ _ l _ => tr.marker_mono hp l)
    (fun _ _ l _ => tr'.marker_mono hp l) h' i (by omega)
  rw [marker,marker,weights,buckets i hi] at e
  exact Nat.add_left_cancel e

theorem Shared.symm (h : Shared tr tr' W) : Shared tr' tr W :=
  ⟨fun i hi => (h.buckets i hi).symm,h.weights.symm,fun i hi => (h.cells i hi).symm⟩

theorem Shared.mesh_eq (h : Shared tr tr' W) (hi : i ≤ B) :
    tr.mesh W i = tr'.mesh W i := by rw [mesh,mesh,h.weights,h.buckets i hi]

theorem Shared.pad_eq (h : Shared tr tr' W) (hp : p ≤ B) (v : ℕ) :
    tr.pad W p v = tr'.pad W p v := by
  refine sum_congr ?_ ?_
  · unfold region crowd
    rw [h.buckets p hp]
    congr 1
    exact filter_congr fun j hj => by simp only [Function.comp_apply,
      h.buckets j (Nat.le_of_lt_succ (mem_range.mp hj))]
  intro j hj
  rw [h.mesh_eq hp,h.mesh_eq (Nat.le_of_lt_succ (mem_range.mp
    (mem_filter.mp (mem_filter.mp hj).1).1))]

theorem roundoff {x y w : ℕ} (hp : 0 < W) (hw : 0 < w)
    (hb : x / W = y / W) (hc : x%W*w/W = y%W*w/W) : x < y + (W/w+1) := by
  have a := Nat.div_add_mod x W
  rw [hb] at a
  have b := Nat.div_add_mod y W
  suffices x%W < y%W+(W/w+1) by omega
  have lt := (Nat.div_lt_iff_lt_mul hp).mp (show x%W*w/W < y%W*w/W + 1 by omega)
  rw [add_mul,one_mul] at lt
  have le := Nat.div_mul_le_self (y%W*w) W
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le w)
  rw [add_mul]
  have hh := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (W/w))
  simp only [Nat.succ_eq_add_one] at hh
  omega

theorem Shared.approx (h : Shared tr tr' W) (hp : 0 < W) (hi : i ≤ B) :
    tr.z W i < tr'.z W i + tr.mesh W i := by
  have e := h.cells i hi
  rw [cell,cell,← h.weights,← h.buckets i hi] at e
  exact roundoff hp (Nat.succ_pos _) (h.buckets i hi) e

theorem Shared.no_overlap (h : Shared tr tr' W) (hp : 0 < W) (hi : i < B) (hj : j < B)
    (hu : tr.u i = tr'.u j) (hq : tr.q i < W) (hq' : tr'.q j < W)
    (he : tr.q i + tr.pad W (tr.u i+1) (tr.v i) =
      tr'.q j + tr'.pad W (tr'.u j+1) (tr'.v j)) : tr'.v j ≤ tr.v i := by
  by_contra! hlt
  have gi := tr.gate i hi
  have gj := tr'.gate j hj
  have huB : tr.u i+1 ≤ B := by have := gi.left;omega
  have hvB : tr.v i+1 ≤ B := by have := gi.right;omega
  have l := (tr.z_gate hi hq).2
  have r := (tr'.z_gate hj hq').1
  rw [← hu] at r he
  rw [← h.pad_eq huB] at he
  have l' : tr.bucket W (tr.u i+1) ≤ tr.bucket W (tr.v i+1)+1 := by
    have := Nat.div_le_div_right (c:=W) (show tr.z W (tr.u i+1) ≤ tr.z W (tr.v i+1)+W by omega)
    rw [Nat.add_div_right _ hp] at this
    exact this
  have r' := tr'.z_mono W hlt
  simp only [Nat.succ_eq_add_one] at r'
  have rr : tr.bucket W (tr.v i+1) ≤ tr.bucket W (tr.u i+1) := by
    rw [h.buckets _ hvB,h.buckets _ huB]
    exact Nat.div_le_div_right (show tr'.z W (tr.v i+1) ≤ tr'.z W (tr.u i+1) by omega)
  have hg := tr.pad_gap (W:=W) (p:=tr.u i+1) (Nat.lt_succ_self _ ) hlt
    (mem_filter.mpr ⟨mem_range.mpr (by omega),l',rr.trans (Nat.le_succ _)⟩)
  have a := h.symm.approx hp huB
  rw [← h.mesh_eq huB] at a
  have b := h.approx hp hvB
  simp only [Nat.succ_eq_add_one] at hg
  omega

theorem Shared.decode (h : Shared tr tr' W) (hp : 0 < W) (hi : i < B) (hj : j < B)
    (hu : tr.u i = tr'.u j) (he : tr.payload W i = tr'.payload W j) :
    (tr.v i = tr'.v j ∧ tr.q i = tr'.q j) ∨ (W ≤ tr.q i ∧ W ≤ tr'.q j) := by
  unfold payload at he
  split_ifs at he with hq hq' hq'
  · have eq := Nat.add_right_cancel he
    have hv := le_antisymm (h.symm.no_overlap hp hj hi hu.symm hq' hq eq.symm)
      (h.no_overlap hp hi hj hu hq hq' eq)
    rw [hv,h.pad_eq (show tr.u i+1 ≤ B by have := (tr.gate i hi).left;omega),hu] at eq
    exact .inl ⟨hv,Nat.add_right_cancel eq⟩
  · omega

end ChainLengths.Trace
