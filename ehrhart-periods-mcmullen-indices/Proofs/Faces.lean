module

public import Proofs.Tip
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace EhrhartCaps
open Set
variable {ι J : Type} {P F V T : Set (ι → ℝ)} {q n : ℕ}

namespace Face

theorem hits (h : Face P F) (hp : Convex ℝ P) (hs : V ⊆ P) {x}
    (hx : x ∈ convexHull ℝ V) (hf : x ∈ F) : ∃ y ∈ V, y ∈ F := by
  by_contra! hne
  have ha : V ⊆ P \ F := fun y hy => ⟨hs hy,hne y hy⟩
  exact (convexHull_min ha (h.2.2.convex_sdiff hp) hx).2 hf

theorem hits_grid (h : Face P F) (hp : Convex ℝ P) (hs : T ⊆ P) (ht : Polytope T q)
    {x} (hx : x ∈ T) (hf : x ∈ F) (hd : q ∣ n) :
    ∃ y ∈ F, Grid ((n:ℝ) • y) := by
  obtain ⟨V,rfl,hV⟩ := ht
  obtain ⟨y,hy,hfy⟩ := h.hits hp ((subset_convexHull ℝ _).trans hs) hx hf
  obtain ⟨u,rfl⟩ := hd
  refine ⟨y,hfy,?_⟩
  rw [Nat.cast_mul,mul_comm,mul_smul]
  exact (hV y hy).mul u

theorem trim (h : Face P F) (hp : Convex ℝ P) (ht : Convex ℝ T)
    (hv : V ⊆ P) (he : ∀ x ∈ V, x ∈ F → x ∈ T) :
    ∀ x ∈ convexHull ℝ V, x ∈ F → x ∈ T := by
  let A := {x ∈ P | x ∈ F → x ∈ T}
  have ha : Convex ℝ A := by
    rw [convex_iff_openSegment_subset]
    intro x hx y hy z hz
    refine ⟨convex_iff_openSegment_subset.mp hp hx.1 hy.1 hz,fun hf => ?_⟩
    exact convex_iff_openSegment_subset.mp ht
      (hx.2 (h.2.2.left_mem_of_mem_openSegment hx.1 hy.1 hf hz))
      (hy.2 (h.2.2.right_mem_of_mem_openSegment hx.1 hy.1 hf hz)) hz
  have hv' : V ⊆ A := fun x hx => ⟨hv hx,he _ hx⟩
  exact fun _ hx => (convexHull_min hv' ha hx).2

theorem no_cross (h : Face P F) {C : Cut ι} (hp : P ⊆ C.region)
    (hb : ∀ x ∈ C.base, x ∉ F) {x} (hx : x ∈ C.cap) (hf : x ∈ F) : F ⊆ C.cap := by
  have hr : C.height x < 0 := lt_of_le_of_ne hx.2 (fun e => hb _ ⟨hx.1,e⟩ hf)
  intro y hy
  have hy' := hp (h.2.2.subset hy)
  refine ⟨hy',?_⟩
  by_contra! hn
  have hc : 0 < C.height y-C.height x := by linarith
  let u := C.height y/(C.height y-C.height x)
  have hu : 0 < u := div_pos hn hc
  have hu' : 0 < 1-u := sub_pos.mpr ((div_lt_one hc).mpr (by linarith))
  have ee : u+(1-u)=1 := by ring
  exact hb _ ⟨C.convex hx.1 hy' hu.le hu'.le ee,by
    rw [C.affine _ _ _ _ ee]
    unfold u;field_simp;ring⟩ (h.2.1 hf hy hu.le hu'.le ee)

end Face

theorem grid_meets {x} (hx : x ∈ F) (hg : Grid ((n:ℝ) • x)) : Meets F n :=
  ⟨x,subset_affineSpan ℝ F hx,hg⟩

theorem base_index [Finite ι] {C : Cut ι} {T : Set (ι → ℝ)} {j : ℕ} (ht : Polytope T q)
    (hcap : C.cap = convexHull ℝ (T ∪ C.base))
    (hbase : Polytope C.base 1) (hd : dim T = j)
    (hf : Face P F) (hP : Convex ℝ P) (hc : C.cap ⊆ P) (hr : P ⊆ C.region)
    (he : ∃ x ∈ C.cap, x ∈ F) :
    Meets F n ∨ (dim F ≤ j ∧ (q ∣ n → Meets F n)) := by
  have hs : T ∪ C.base ⊆ C.cap := by rw [hcap];exact subset_convexHull _ _
  have ht' : T ⊆ P := subset_union_left.trans (hs.trans hc)
  by_cases h : Meets F n
  · exact .inl h
  have hb : ∀ x ∈ C.base, x ∉ F := by
    intro x hx hf'
    obtain ⟨y,hy,hg⟩ := hf.hits_grid hP (C.base_subset.trans hc) hbase hx hf' (one_dvd n)
    exact h (grid_meets hy hg)
  obtain ⟨x,hx,hfx⟩ := he
  have hfc := hf.no_cross hr hb hx hfx
  have hft : F ⊆ T := by
    rw [hcap] at hfc
    intro y hy
    exact hf.trim hP ht.convex (hs.trans hc)
      (fun z hz hf' => hz.resolve_right (fun h => hb z h hf')) _ (hfc hy) hy
  right
  refine ⟨hd ▸ Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono _ hft)),fun e => ?_⟩
  obtain ⟨y,hy,hg⟩ := hf.hits_grid hP ht' ht (hft hfx) hfx e
  exact grid_meets hy hg

end EhrhartCaps
