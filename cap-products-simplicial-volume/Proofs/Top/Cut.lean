module

public import Proofs.Top.Region

/-! The two-sector cover of one nonzero coordinate and its overlap retraction. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine

variable {a j k : Idx n} {x : Space n} {S : Idx n → Set ℂ} {W : Set ℂ}

lemma pull_open (a j : Idx n) (p : IsOpen W) :
    IsOpen (chart a ∩ (fun x => read a x j) ⁻¹' W) :=
  (continuous_read _ _).isOpen_inter_preimage (chart_open _) p

lemma branch_cover (l : j ≠ a) (h : S j = puncture) :
    Cover (branch a S j above) (branch a S j below) := by
  intro x hx
  rw [split_branch l h] at hx ⊢
  have v := hx.2 _ l
  rw [h] at v
  by_cases t : -|(read a x j).re| < (read a x j).im
  · left
    refine ⟨_,pull_open a j (W:={z : ℂ | -|z.re| < z.im})
      (isOpen_lt Complex.continuous_re.abs.neg Complex.continuous_im),
      ⟨hx.1,t⟩,fun y q g => ?_⟩
    have u := q.2 j l
    rw [h] at u
    refine (mem_branch l).mpr ⟨q.1,⟨u,?_⟩,fun k p _ => q.2 k p⟩
    exact le_of_lt g.2
  right
  have low : (read a x j).im < |(read a x j).re| := by
    by_contra! p
    have r := abs_nonneg (read a x j).re
    have b : |(read a x j).re| = 0 := by linarith
    exact v (Complex.ext (abs_eq_zero.mp b) (by rw [Complex.zero_im];linarith))
  refine ⟨_,pull_open a j (W:={z : ℂ | z.im < |z.re|})
    (isOpen_lt Complex.continuous_im Complex.continuous_re.abs),
    ⟨hx.1,low⟩,fun y q g => ?_⟩
  have u := q.2 j l
  rw [h] at u
  refine (mem_branch l).mpr ⟨q.1,⟨u,?_⟩,fun k p _ => q.2 k p⟩
  exact le_of_lt g.2

lemma branch_apart (l : j ≠ a) (S : Idx n → Set ℂ) :
    Apart (branch a S j west) (branch a S j east) := by
  constructor
  refine ⟨_,_,pull_open a j (W:={z : ℂ | z.re < 0})
    (isOpen_lt Complex.continuous_re continuous_const),
    pull_open a j (W:={z : ℂ | 0 < z.re}) (isOpen_lt continuous_const Complex.continuous_re),
    ?_,?_,?_⟩
  · rw [Set.disjoint_left]
    exact fun x u v => lt_asymm (show (read a x j).re < 0 from u.2) v.2
  · intro x hx
    exact ⟨hx.1,((mem_branch l).mp hx).2.1.1⟩
  intro x hx
  exact ⟨hx.1,((mem_branch l).mp hx).2.1.1⟩

def branch_retract (l : j ≠ a) (S : Idx n → Set ℂ) :
    Retract (branch a S j above) (branch a S j east) := by
  let z (x : Space n) := Function.update (read a x) j (clamp (read a x j))
  refine ⟨fun x => param a (z x),?_,?_,?_⟩
  · apply (continuous_param a).comp_continuousOn
    apply continuousOn_pi.mpr
    intro k
    by_cases q : k = j
    · subst k
      simp only [z,Function.update_self]
      exact clamp_cont.comp_continuousOn ((continuous_read a j).mono (region_sub _ _))
    simp only [z,Function.update_of_ne q]
    exact (continuous_read a k).mono (region_sub _ _)
  · intro x h
    obtain ⟨_,u,f⟩ := (mem_branch l).mp h
    apply region_param
    intro k e
    by_cases q : k=j
    · subst k
      simpa [z] using clamp_mem u
    simpa [z,q] using f k e q
  intro x h
  obtain ⟨p,u,_⟩ := (mem_branch l).mp h
  have e : z x = read a x := by simp [z,clamp_fix u]
  rw [e,param_read p]

def seam (l : j ≠ a) (S : Idx n → Set ℂ) :
    Seam (branch a S j above) (branch a S j below) (branch a S j west) (branch a S j east) :=
  ⟨overlap_branch l S,branch_apart l S,branch_retract l S⟩

end Affine

end CapVolume.Top
