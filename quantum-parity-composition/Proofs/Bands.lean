module

public import Proofs.Oracle

/-! Cutting query sectors into orthogonal polynomial bands. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A : Type} [Fintype W] {S T R : Submodule ℝ (Vec W)}

theorem proj_commute {P : Op W} (ha : ∀ u v, inner (P u) v = inner u (P v))
    (h : ∀ u ∈ S, P u ∈ S) (v : Vec W) : proj S (P v) = P (proj S v) := by
  apply ext_inner
  intro u
  rw [proj_adj,ha,symm v,← proj_test (h _ (proj_mem _ u)) v,ha,symm (proj S u),proj_test (h _ (proj_mem _ v))]

namespace Oracle
variable (P : Oracle A W)

abbrev stable (P : Oracle A W) (S : Submodule ℝ (Vec W)) := ∀ i u, u ∈ S → P.part i u ∈ S

def cut (h : P.stable S) : Oracle A W where
  part i := (P.part i).comp (proj S)
  adj i u v := by
    simp only [LinearMap.comp_apply]
    rw [P.adj,proj_adj,proj_commute (P.adj i) (h i)]
  idem i u := by simp only [LinearMap.comp_apply,proj_fixed (h i _ (proj_mem _ _)),P.idem]
  disjoint i j he u := by
    simp only [LinearMap.comp_apply,proj_fixed (h j _ (proj_mem _ _)),P.disjoint _ _ he]

theorem cut_apply (h : P.stable S) (i : A) (v : Vec W) :
    (P.cut h).part i v = P.part i (proj S v) := rfl

def band (h : P.stable S) (k : P.stable T) (hk : S ≤ T) : Oracle A W where
  part i := (P.cut k).part i - (P.cut h).part i
  adj i u v := by simp [(P.cut k).adj,(P.cut h).adj]
  idem i u := by
    simp only [LinearMap.sub_apply,map_sub,cut_apply,proj_fixed (k i _ (proj_mem _ _)),
      proj_fixed (hk (h i _ (proj_mem _ _))),proj_fixed (h i _ (proj_mem _ _)),
      proj_commute (P.adj i) (h i),proj_nested hk,P.idem]
    abel
  disjoint i j he u := by
    simp only [LinearMap.sub_apply,map_sub,cut_apply,proj_fixed (k j _ (proj_mem _ _)),
      proj_fixed (hk (h j _ (proj_mem _ _))),proj_fixed (h j _ (proj_mem _ _)),
      proj_commute (P.adj j) (h j),proj_nested hk,P.disjoint _ _ he]
    abel

theorem band_apply (h : P.stable S) (k : P.stable T) (hk : S ≤ T) (i : A) (v : Vec W) :
    (P.band h k hk).part i v = P.part i (proj T v) - P.part i (proj S v) := rfl

theorem band_mem (h : P.stable S) (k : P.stable T) (hk : S ≤ T) (i : A) (v : Vec W) :
    (P.band h k hk).part i v ∈ T := by
  rw [band_apply]
  exact T.sub_mem (k i _ (proj_mem _ _)) (hk (h i _ (proj_mem _ _)))

theorem band_zero (h : P.stable S) (k : P.stable T) (hk : S ≤ T) (i : A) {v : Vec W}
    (hv : v ∈ S) : (P.band h k hk).part i v = 0 := by
  rw [band_apply,proj_fixed hv,proj_fixed (hk hv),sub_self]

theorem band_add (h : P.stable S) (k : P.stable T) (l : P.stable R)
    (hk : S ≤ T) (hl : T ≤ R) (i : A) :
    (P.band h l (hk.trans hl)).part i =
      (P.band h k hk).part i + (P.band k l hl).part i := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.add_apply,band_apply]
  abel

variable [Fintype A]

theorem band_step (h : P.stable S) (k : P.stable T) (hk : S ≤ T) (x : Cube A)
    {v : Vec W} (hv : v ∈ T) : (P.band h k hk).step x v ∈ T := by
  exact T.add_mem hv (T.sum_mem fun i _ => T.smul_mem _ (P.band_mem h k hk i v))

theorem band_full (h : P.stable S) (k : P.stable T) (hk : S ≤ T) (x : Cube A)
    {v : Vec W} (hv : v ∈ T) (hs : S=⊥) : (P.band h k hk).step x v = P.step x v := by
  have he : proj S v = 0 := by
    have := proj_mem S v
    rw [hs,Submodule.mem_bot] at this;rw [hs];exact this
  simp [step,band_apply,proj_fixed hv,he]

theorem band_idle (h : P.stable S) (x : Cube A) (v : Vec W) :
    (P.band h h le_rfl).step x v = v := by simp [step,band_apply]

end Oracle
end ParityComposition
