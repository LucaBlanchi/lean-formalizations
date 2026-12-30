module
public import Proofs.Pencil.Density
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Small (D : Form K V) := ∃ g : Dual K V, ∀ x ∈ radical D, g x = 0 → x = 0

theorem Small.ray_eq {D : Form K V} (hd : Small D) : ∃ v, radical D = ray K v := by
  obtain ⟨g,hg⟩ := hd
  by_cases he : ∃ x ∈ radical D, x ≠ 0
  · obtain ⟨x,hx,h0⟩ := he
    have hu : g x ≠ 0 := fun h => h0 (hg x hx h)
    refine ⟨x,le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr hx)⟩
    intro y hy
    refine Submodule.mem_span_singleton.mpr ⟨g y / g x, sub_eq_zero.mp ?_⟩
    exact hg _ ((radical D).sub_mem ((radical D).smul_mem _ hx) hy)
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hu,sub_self])
  refine ⟨0,le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (Submodule.zero_mem _))⟩
  intro x hx
  by_cases h : x = 0
  · rw [h]; exact Submodule.zero_mem _
  exact (he ⟨x,hx,h⟩).elim

theorem Small.scale {D : Form K V} (hd : Small D) {t : K} (ht : t ≠ 0) : Small (t • D) := by
  obtain ⟨g,hg⟩ := hd
  refine ⟨g,fun x hx => hg x ?_⟩
  apply (rad_iff _ _).mpr
  intro y
  have hh : t * D.val x y = 0 := (rad_iff _ _).mp hx y
  exact (mul_eq_zero.mp hh).resolve_left ht

theorem Small.pullback {D : Form K V} (hd : Small D) (T : W ≃ₗ[K] V) :
    Small (pull T.toLinearMap D) := by
  obtain ⟨g,hg⟩ := hd
  refine ⟨g.comp T.toLinearMap,fun x hx h => T.injective ?_⟩
  rw [map_zero]
  refine hg (T x) ((rad_iff _ _).mpr fun y => ?_) h
  simpa using (rad_iff _ _).mp hx (T.symm y)

variable {r : ℕ}

theorem small_first (t : K) : Small (A K r + t • B K r) := by
  refine ⟨(LinearMap.proj (Fin.last r)).comp (LinearMap.fst K _ _),fun x hx hl => ?_⟩
  have h (y : Space K r) : (A K r).val x y + t * (B K r).val x y = 0 :=
    (rad_iff _ _).mp hx y
  have g (y : Space K r) : (A K r).val y x + t * (B K r).val y x = 0 := by
    rw [skew _ x,skew (B K r) x,mul_neg,← neg_add,h,neg_zero]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · change x.1 i = 0
    induction i using Fin.reverseInduction with
    | last => exact hl
    | cast i ih => simpa [ih] using h (f K i)
  change x.2 j = 0
  suffices ∀ i : Fin (r+1), (B K r).val (e K i) x = 0 by simpa using this j.succ
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => simpa [ih] using g (e K i.castSucc)

theorem Regular.small {p : Pair K r} (h : Regular p) (t : K) : Small (p.1 + t • p.2) := by
  obtain ⟨T,rfl⟩ := h
  exact (small_first t).pullback T

theorem Regular.joint (hr : 0 < r) {p : Pair K r} (h : Regular p) (x : Space K r)
    (u : x ∈ radical p.1) (v : x ∈ radical p.2) : x = 0 := by
  obtain ⟨T,rfl⟩ := h
  have ha (y : Space K r) : (A K r).val (T x) y = 0 := by
    simpa [pairOf] using (rad_iff _ _).mp u (T.symm y)
  have hb (y : Space K r) : (B K r).val (T x) y = 0 := by
    simpa [pairOf] using (rad_iff _ _).mp v (T.symm y)
  apply T.injective
  rw [map_zero]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · cases i using Fin.cases with
    | zero => simpa using ha (f K (⟨0,hr⟩ : Fin r))
    | succ i => simpa using hb (f K i)
  simpa [skew (A K r) (e K j.castSucc)] using ha (e K j.castSucc)

end WordTests.Pencil
