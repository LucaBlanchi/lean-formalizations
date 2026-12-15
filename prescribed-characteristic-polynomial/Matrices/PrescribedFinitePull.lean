module

public import Matrices.PrescribedFiniteResidue

@[expose] public section

namespace Matrices.Prescribed
open NumberField LocalOrder
noncomputable section
variable {K : Type} [Field K] [NumberField K] {a k d : ℕ}

theorem integralVec.add {x y : Fin a → FinRing K} (hx : integralVec x) (hy : integralVec y) :
    integralVec (x+y) := fun i => (finInt K).add_mem (hx i) (hy i)

theorem integralVec.smul {x : Fin a → FinRing K} (hx : integralVec x)
    {t : FinRing K} (ht : t ∈ finInt K) : integralVec (t • x) :=
  fun i => (finInt K).mul_mem ht (hx i)

theorem integralVec.nsmul {x : Fin a → FinRing K} (hx : integralVec x)
    (d : ℕ) : integralVec (d • x) :=
  fun i => (finInt K).toAddSubgroup.nsmul_mem (hx i) _

abbrev FinLattice (K : Type) [Field K] [NumberField K] (a : ℕ) :=
  Submodule ℤ (Fin a → FinRing K)

def finitePull (L : FinLattice K a) := L.comap diagVec

def Thick (L : FinLattice K a) :=
  ∃ d : ℕ,d ≠ 0 ∧ ∀ x, integralVec x → d • x ∈ L

theorem finite_pull_global {L : FinLattice K a} (P : PowerOrder (𝓞 K) k)
    (hl : ∀ x ∈ L, integralVec x) (ht : Thick L)
    (hb : ∀ x ∈ L,diagInt K P.θ • x ∈ L)
    (hs : ∀ x,diagVec x ∈ Submodule.span (finInt K) (L : Set (Fin a → FinRing K))) :
    P.IsGlobal (finitePull L) := by
  obtain ⟨d,hd,h⟩ := ht
  refine ⟨fun x hx => ?_,?_⟩
  · change diagVec (P.θ • x) ∈ L
    rw [diagVec_smul]
    exact hb _ hx
  let W := Submodule.span (𝓞 K) (finitePull L : Set (Fin a → 𝓞 K))
  have aux (x) (hx : x ∈ Submodule.span (finInt K) (L : Set (Fin a → FinRing K))) :
      ∃ y ∈ W,∃ z,integralVec z ∧ x = diagVec y + d • z := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,z,hz,he⟩ := finite_vec_approx hd (hl x hx)
      have hy : diagVec y ∈ L := by
        rw [he] at hx
        simpa using L.sub_mem hx (h z hz)
      exact ⟨y,Submodule.subset_span (show y ∈ finitePull L from hy),z,hz,he⟩
    | zero => exact ⟨0,W.zero_mem,0,fun _ => (finInt K).zero_mem,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu,w,hw,rfl⟩ := hx
      obtain ⟨v,hv,z,hz,rfl⟩ := hy
      exact ⟨u+v,W.add_mem hu hv,w+z,hw.add hz,by rw [map_add,smul_add,add_add_add_comm]⟩
    | smul b x _ hx =>
      obtain ⟨u,hu,w,hw,he⟩ := hx
      obtain ⟨t,z,hz,hb⟩ := finite_mod_approx hd b.property
      refine ⟨t • u,W.smul_mem t hu,z • diagVec u + b.val • w,
        ((integralVec_diag u).smul hz).add (hw.smul b.property),?_⟩
      change b.val • x = _
      rw [diagVec_smul,he,smul_add,smul_add,smul_comm b.val d,← add_assoc]
      congr 1
      rw [← smul_assoc,← add_smul,hb]
  apply top_unique
  intro x _
  obtain ⟨u,hu,w,hw,he⟩ := aux (diagVec x) (hs x)
  obtain ⟨z,hz⟩ := diagVec_div hd hw (x:=x-u) (by rw [map_sub,he,add_sub_cancel_left])
  have hr : x-u ∈ W := by
    rw [hz]
    apply Submodule.subset_span
    change diagVec (d • z) ∈ L
    rw [map_nsmul]
    exact h _ (integralVec_diag z)
  simpa using W.add_mem hr hu

theorem finite_pull_mono {L J : FinLattice K a}
    (hl : ∀ x ∈ L, integralVec x) (hL : Thick L) (hJ : Thick J)
    (he : finitePull L ≤ finitePull J) : L ≤ J := by
  obtain ⟨d,hd,h⟩ := hL
  obtain ⟨e,he',h'⟩ := hJ
  intro x hx
  obtain ⟨y,z,hz,hx'⟩ := finite_vec_approx (mul_ne_zero hd he') (hl x hx)
  have hy : diagVec y ∈ L := by
    rw [hx',mul_smul] at hx
    simpa using L.sub_mem hx (h _ (hz.nsmul e))
  rw [hx',mul_comm d e,mul_smul]
  exact J.add_mem (he (show y ∈ finitePull L from hy)) (h' _ (hz.nsmul d))

theorem thick_conductor {L : FinLattice K a} (P : PowerOrder (𝓞 K) k)
    (ht : Thick L) (hs : P.IsGlobal (finitePull L)) (x : Fin a → FinRing K)
    (hx : integralVec x) : P.R.toAddSubgroup.index • x ∈ L := by
  obtain ⟨d,hd,h⟩ := ht
  obtain ⟨y,z,hz,rfl⟩ := finite_vec_approx hd hx
  rw [smul_add,← map_nsmul]
  exact L.add_mem (P.global_conductor hs y) (L.toAddSubgroup.nsmul_mem (h z hz) _)

end
end Matrices.Prescribed
