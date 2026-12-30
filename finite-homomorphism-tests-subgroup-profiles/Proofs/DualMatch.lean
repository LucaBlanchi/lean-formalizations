module

public import Proofs.Subspaces
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ}

structure Match (F : Type) [Field F] [Algebra F K] (a b : K) where
  mate : Submodule F K → Submodule F K
  inj : Function.Injective mate
  S : Submodule F K → K ≃ₗ[F] K
  mem : ∀ W x, x ∈ W ↔ S W x ∈ mate W
  intertwine : ∀ W, W ≠ ⊤ → ∀ x ∈ W, S W (a*x) = b * S W x

structure DualMatch (F : Type) [Field F] [Algebra F K] (a b : K) where
  mate : Submodule F K → Submodule F K
  inj : Function.Injective mate
  S : Submodule F K → K ≃ₗ[F] K
  mem : ∀ W x, x ∈ W ↔ S W x ∈ mate W
  intertwine : ∀ W, W ≠ ⊥ → ∀ x, S W (a*x) - b * S W x ∈ mate W

lemma exists_match [Fintype F] [Fintype K] (h : n+1 = finrank F K) (a b : K)
    (ha : n < (minpoly F a).natDegree) (hb : n < (minpoly F b).natDegree) :
    Nonempty (Match F a b) := by
  obtain ⟨e,he⟩ := matching h a b ha hb
  choose T hT ht using he
  let f (W : Submodule F K) := if h : W ≠ ⊤ then (e ⟨W,h⟩).val else ⊤
  let S (W : Submodule F K) := if h : W ≠ ⊤ then T ⟨W,h⟩ else LinearEquiv.refl F K
  refine ⟨⟨f,?_,S,?_,?_⟩⟩
  · intro W V h
    unfold f at h
    split at h <;> split at h
    · exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · exact False.elim ((e _).property h)
    · exact False.elim ((e _).property h.symm)
    · simp_all
  · intro W x
    by_cases hw : W ≠ ⊤
    · simp only [f,S,dite_eq_left hw]
      exact hT ⟨W,hw⟩ x
    · simp [f,not_ne_iff.mp hw]
  · intro W hw x hx
    simp only [S,dite_eq_left hw]
    exact ht ⟨W,hw⟩ x hx

variable [FiniteDimensional F K]

lemma symmetric_duality (F K : Type) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] :
    ∃ e : K ≃ₗ[F] Dual F K, (∀ x y, e x y = e y x) ∧ ∀ x y a, e x (a*y) = e (a*x) y := by
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1:K) ≠ 0)
  let t : K →ₗ[F] Dual F K := {
    toFun x := {
      toFun y := L (x*y)
      map_add' _ _ := by rw [mul_add,map_add]
      map_smul' c y := by rw [mul_smul_comm,map_smul]; rfl }
    map_add' x y := LinearMap.ext fun z => by
      change L ((x+y)*z) = L (x*z) + L (y*z)
      rw [add_mul,map_add]
    map_smul' c x := LinearMap.ext fun y => by
      change L ((c • x)*y) = c • L (x*y)
      rw [smul_mul_assoc,map_smul] }
  have inj : Function.Injective t := by
    intro x y he
    by_contra hn
    have e : L ((x-y)*(x-y)⁻¹) = 0 := by
      rw [sub_mul,map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun he _)
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hn),hL] at e
    exact one_ne_zero e
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := t)
    (by simp)).mp inj
  refine ⟨LinearEquiv.ofBijective t ⟨inj,surj⟩,fun x y => congrArg L (mul_comm x y),?_⟩
  exact fun x y a => congrArg L (show x * (a*y) = a*x*y by ac_rfl)

def perp (e : K ≃ₗ[F] Dual F K) (W : Submodule F K) : Submodule F K where
  carrier := {x | ∀ y ∈ W, e x y = 0}
  zero_mem' := fun y _ => by simp
  add_mem' {x y} hx hy := fun z hz => by rw [map_add,LinearMap.add_apply,hx z hz,hy z hz,zero_add]
  smul_mem' c x hx := fun z hz => by rw [map_smul,LinearMap.smul_apply,hx z hz,smul_zero]

lemma dual_match {a b : K} (h : Match F a b) : Nonempty (DualMatch F a b) := by
  obtain ⟨e,hs,hm⟩ := symmetric_duality F K
  have inv (W : Submodule F K) : perp e (perp e W) = W := by
    ext x
    constructor
    · intro hx
      by_contra hn
      obtain ⟨f,hf,hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
      obtain ⟨y,rfl⟩ := e.surjective f
      have hy : y ∈ perp e W := by
        intro z hz
        have hmem : e y z ∈ W.map (e y) := Submodule.mem_map.mpr ⟨z,hz,rfl⟩
        rwa [hW,Submodule.mem_bot] at hmem
      exact hf ((hs _ _).trans (hx y hy))
    · exact fun hx y hy => (hs _ _).trans (hy x hx)
  have hinj := Function.LeftInverse.injective (show Function.LeftInverse (perp e) (perp e) from inv)
  let S (W : Submodule F K) := e.trans ((h.S (perp e W)).symm.dualMap.trans e.symm)
  have key (W : Submodule F K) (x y : K) :
      e (S W x) (h.S (perp e W) y) = e x y := by
    simp [S]
  refine ⟨⟨perp e ∘ h.mate ∘ perp e,hinj.comp (h.inj.comp hinj),S,?_,?_⟩⟩
  · intro W x
    constructor
    · intro hx z hz
      obtain ⟨y,rfl⟩ := (h.S (perp e W)).surjective z
      rw [key,hs]
      exact (show y ∈ perp e W from (h.mem _ y).mpr hz) x hx
    · intro hx
      rw [← inv W]
      intro z hz
      rw [← key W]
      exact hx _ ((h.mem _ z).mp hz)
  intro W hn x z hz
  have hp : perp e W ≠ ⊤ := by
    intro htop
    apply hn
    apply hinj
    rw [htop]
    exact (top_unique (fun x _ y hy => by rw [show y = 0 from hy,map_zero])).symm
  obtain ⟨y,rfl⟩ := (h.S (perp e W)).surjective z
  have hy := (h.mem _ y).mpr hz
  rw [map_sub,LinearMap.sub_apply,key,← hm (S W x) _ b,← h.intertwine _ hp _ hy,key,hm,sub_self]

end TwoProfiles.Siblings
