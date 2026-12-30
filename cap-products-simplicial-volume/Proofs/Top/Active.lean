module

public import Proofs.Top.Cut
public import Proofs.Top.Reduction

/-! Real coordinates in an affine chart and the complement of a coordinate subspace. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine

abbrev Axis (n : ℕ) := Idx n × Bool

variable {a : Idx n} {J : Finset (Axis n)} {i j : Axis n} {r : ℝ} {x : Space n}

def scalar (i : Axis n) (z : Idx n → ℂ) := if i.2 then (z i.1).im else (z i.1).re

def stick (i : Axis n) (r : ℝ) (k : Idx n) : ℂ :=
  if k=i.1 then (if i.2 then r*Complex.I else r) else 0

lemma scalar_stick (i j : Axis n) (r : ℝ) :
    scalar j (stick i r) = if j=i then r else 0 := by
  rcases i with ⟨i,s⟩
  rcases j with ⟨j,t⟩
  by_cases q : j=i <;> cases s <;> cases t <;> simp [scalar,stick,q]

lemma scalar_blend (i : Axis n) (t : I) (z w : Idx n → ℂ) :
    scalar i (fun k => blend t (z k) (w k)) =
    (1-t.val)*scalar i z + t.val*scalar i w := by
  rcases i with ⟨i,s⟩
  cases s <;> simp [scalar,blend_re,blend_im]

lemma scalar_param (p : i.1 ≠ a) (z : Idx n → ℂ) :
    scalar i (read a (param a z)) = scalar i z := by simp [scalar,read_param p]

lemma scalar_continuous (a : Idx n) (i : Axis n) :
    ContinuousOn (fun x => scalar i (read a x)) (chart a) := by
  rcases i with ⟨i,s⟩
  cases s
  · exact Complex.continuous_re.comp_continuousOn (continuous_read _ _)
  exact Complex.continuous_im.comp_continuousOn (continuous_read _ _)

def active (a : Idx n) (J : Finset (Axis n)) :=
  {x | x ∈ chart a ∧ ∃ i ∈ J, scalar i (read a x) ≠ 0}

def side (a : Idx n) (J : Finset (Axis n)) (i : Axis n) (r : ℝ) :=
  {x | x ∈ chart a ∧ ((∃ j ∈ J, scalar j (read a x) ≠ 0) ∨ 0 < r * scalar i (read a x))}

lemma side_open (a : Idx n) (J : Finset (Axis n)) (i : Axis n) (r : ℝ) :
    IsOpen (side a J i r) := by
  have e : side a J i r = (⋃ j ∈ J, chart a ∩ (fun x => scalar j (read a x)) ⁻¹' ({0}ᶜ : Set ℝ))
      ∪ (chart a ∩ (fun x => r*scalar i (read a x)) ⁻¹' Set.Ioi 0) := by
    ext x
    simp [side]
  rw [e]
  apply IsOpen.union
  · exact isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      (scalar_continuous a j).isOpen_inter_preimage (chart_open _) isClosed_singleton.isOpen_compl
  exact (continuousOn_const.mul (scalar_continuous a i)).isOpen_inter_preimage
    (chart_open _) isOpen_Ioi

lemma active_nonempty (a : Idx n) (p : ∀ i ∈ J, i.1 ≠ a) (u : J.Nonempty) :
    (active a J).Nonempty := by
  obtain ⟨i,h⟩ := u
  refine ⟨param a (stick i 1),param_chart _ _,i,h,?_⟩
  rw [scalar_param (p i h),scalar_stick];simp

lemma side_union (a : Idx n) (J : Finset (Axis n)) (i : Axis n) :
    side a J i 1 ∪ side a J i (-1) = active a (insert i J) := by
  ext x
  simp only [Set.mem_union,side,active,Set.mem_ofPred_eq,one_mul,neg_one_mul,neg_pos,
    Finset.exists_mem_insert]
  have e : scalar i (read a x) ≠ 0 ↔
      0 < scalar i (read a x) ∨ scalar i (read a x) < 0 := ne_iff_lt_or_gt.trans or_comm
  rw [e]
  constructor
  · rintro (⟨g,f|l⟩|⟨g,f|l⟩)
    · exact ⟨g,.inr f⟩
    · exact ⟨g,.inl (.inl l)⟩
    · exact ⟨g,.inr f⟩
    exact ⟨g,.inl (.inr l)⟩
  rintro ⟨g,(l|l)|f⟩
  · exact .inl ⟨g,.inr l⟩
  · exact .inr ⟨g,.inr l⟩
  exact .inl ⟨g,.inl f⟩

lemma side_inter (a : Idx n) (J : Finset (Axis n)) (i : Axis n) :
    side a J i 1 ∩ side a J i (-1) = active a J := by
  ext x
  change (_ ∧ (_ ∨ 0 < 1 * scalar i (read a x))) ∧
    (_ ∧ (_ ∨ 0 < -1 * scalar i (read a x))) ↔ _
  constructor
  · rintro ⟨⟨h,p|q⟩,_,t⟩
    · exact ⟨h,p⟩
    exact ⟨h,t.resolve_right (by linarith)⟩
  rintro ⟨h,p⟩
  exact ⟨⟨h,.inl p⟩,h,.inl p⟩

end Affine

end CapVolume.Top
