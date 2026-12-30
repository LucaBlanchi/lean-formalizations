module

public import Proofs.Top.Sector

/-! Coordinate regions in one affine chart. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine

variable {a j k : Idx n} {x : Space n} {S : Idx n → Set ℂ} {W : Set ℂ}

def region (a : Idx n) (S : Idx n → Set ℂ) :=
  {x | x ∈ chart a ∧ ∀ j, j ≠ a → read a x j ∈ S j}

lemma region_sub (a : Idx n) (S : Idx n → Set ℂ) : region a S ⊆ chart a := fun _ h => h.1

lemma region_param {z : Idx n → ℂ} (h : ∀ j, j ≠ a → z j ∈ S j) :
    param a z ∈ region a S := by
  refine ⟨param_chart _ _,fun j p => ?_⟩
  rw [read_param p]
  exact h _ p

lemma unpunctured (a : Idx n) (h : ∀ j, Star (S j)) : TopBound (region a S) 0 := by
  unfold Star at h
  choose z hz using h
  let f (u : I × Space n) (j : Idx n) := blend u.1 (read a u.2 j) (z j)
  have hc : ContinuousOn f (Set.univ ×ˢ region a S) := by
    apply continuousOn_pi.mpr
    intro j
    have d : ContinuousOn (fun u : I × Space n => read a u.2 j) (Set.univ ×ˢ region a S) :=
      (continuous_read _ _).comp continuous_snd.continuousOn (fun _ q => q.2.1)
    have t : ContinuousOn (fun u : I × Space n => u.1.val) (Set.univ ×ˢ region a S) :=
      (continuous_subtype_val.comp continuous_fst).continuousOn
    unfold f blend
    exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub t)).mul d).add
      ((Complex.continuous_ofReal.comp_continuousOn t).mul continuousOn_const)
  apply Contraction.top
  refine ⟨param a z,fun u => param a (f u),(continuous_param a).comp_continuousOn hc,
    fun t x hx => region_param fun j p => hz j t _ (hx.2 j p),?_,?_⟩
  · intro x hx
    dsimp [f]
    simpa using param_read hx.1
  intro x _
  simp [f]

def branch (a : Idx n) (S : Idx n → Set ℂ) (j : Idx n) (W : Set ℂ) :=
  region a (Function.update S j W)

lemma mem_branch (l : j ≠ a) :
    x ∈ branch a S j W ↔ x ∈ chart a ∧ read a x j ∈ W ∧
      ∀ k, k ≠ a → k ≠ j → read a x k ∈ S k := by
  constructor
  · intro h
    refine ⟨h.1,by simpa using h.2 j l,fun k p t => ?_⟩
    simpa [t] using h.2 k p
  rintro ⟨h,r,f⟩
  refine ⟨h,fun k p => ?_⟩
  by_cases t : k=j
  · subst k;simpa
  simpa [t] using f k p t

lemma split_branch (l : j ≠ a) (h : S j = puncture) :
    branch a S j above ∪ branch a S j below = region a S := by
  ext x
  rw [Set.mem_union,mem_branch l,mem_branch l]
  constructor
  · rintro (⟨t,u,v⟩|⟨t,u,v⟩) <;> refine ⟨t,fun k p => ?_⟩ <;> by_cases q : k=j
    · subst k;rw [h];exact u.1
    · exact v k p q
    · subst k;rw [h];exact u.1
    exact v k p q
  intro t
  have v := t.2 j l
  rw [h,←plane_split] at v
  exact v.imp (fun g => ⟨t.1,g,fun k p _ => t.2 k p⟩)
    (fun g => ⟨t.1,g,fun k p _ => t.2 k p⟩)

lemma overlap_branch (l : j ≠ a) (S : Idx n → Set ℂ) :
    branch a S j above ∩ branch a S j below = branch a S j west ∪ branch a S j east := by
  ext x
  simp only [Set.mem_inter_iff,Set.mem_union,mem_branch l]
  constructor
  · rintro ⟨⟨h,p,t⟩,_,q,_⟩
    have g : read a x j ∈ above ∩ below := ⟨p,q⟩
    rw [plane_overlap] at g
    exact g.imp (fun r => ⟨h,r,t⟩) (fun r => ⟨h,r,t⟩)
  rintro (⟨h,p,t⟩|⟨h,p,t⟩)
  · have g := (show read a x j ∈ above ∩ below by rw [plane_overlap];exact .inl p)
    exact ⟨⟨h,g.1,t⟩,h,g.2,t⟩
  have g := (show read a x j ∈ above ∩ below by rw [plane_overlap];exact .inr p)
  exact ⟨⟨h,g.1,t⟩,h,g.2,t⟩

end Affine

end CapVolume.Top
