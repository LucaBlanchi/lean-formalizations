module

public import Proofs.Flow
public import Proofs.Core

@[expose] public section

set_option synthInstance.maxSize 256
set_option maxHeartbeats 1500000

open Set Filter
open scoped Topology

namespace ProductRigidity

variable {K V ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V]

variable {e : V} {A : ι → V →L[K] V} {p : V →L[K] V} {μ ν ρ : V →L[K] V →L[K] V}
    {d δ D : V →L[K] V}

theorem Orbit.refl : Orbit e A p μ d μ d :=
  ⟨ContinuousLinearEquiv.refl K V, rfl, fun _ _ => rfl, fun _ => Iff.rfl,
    fun _ _ => rfl, fun _ => rfl⟩

theorem Orbit.symm (h : Orbit e A p μ d ν δ) : Orbit e A p ν δ μ d := by
  obtain ⟨g, ge, ga, gp, gm, gd⟩ := h
  refine ⟨g.symm, g.symm_apply_eq.mpr ge.symm, ?_, ?_, ?_, ?_⟩
  · intro i x
    apply g.injective
    simp [ga]
  · intro x
    simpa using (gp (g.symm x)).symm
  · intro x y
    apply g.injective
    simp [gm]
  · intro x
    apply g.injective
    simp [gd]

theorem Orbit.trans (h : Orbit e A p μ d ν δ) (k : Orbit e A p ν δ ρ D) :
    Orbit e A p μ d ρ D := by
  obtain ⟨g, ge, ga, gp, gm, gd⟩ := h
  obtain ⟨f, fe, fa, fp, fm, fd⟩ := k
  exact ⟨g.trans f, (congrArg f ge).trans fe, fun i x => (congrArg f (ga i x)).trans (fa _ _),
    fun x => (fp _).trans (gp _), fun x y => (congrArg f (gm x y)).trans (fm _ _),
    fun x => (congrArg f (gd x)).trans (fd _)⟩

theorem global_of_local (R : ℝ → ℝ → Prop) (hrefl : ∀ t, R t t)
    (hs : ∀ s t, R s t → R t s) (htr : ∀ x y z, R x y → R y z → R x z)
    (hl : ∀ t, ∀ᶠ s in 𝓝 t, R t s) (a b : ℝ) : R a b := by
  let S := {t | R a t}
  have cl : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_iff_mem_nhds.mpr ?_⟩
    · intro t ht
      exact (hl t).mono fun s hts has => ht (htr a s t has (hs t s hts))
    · intro t ht
      exact (hl t).mono fun s hts => htr a t s ht hts
  have hb : b ∈ S := by rw [cl.eq_univ ⟨a, hrefl a⟩]; trivial
  exact hb

variable [NormedSpace ℝ V] [IsScalarTower ℝ K V] [CompleteSpace V]
attribute [local instance] scalarContinuity

/-- Integrate inner variations of products and differentials. We use the
inverse change of basis to obtain the same vector ODE in each check. -/
theorem transport {m m' : ℝ → V →L[K] V →L[K] V} {q q' h : ℝ → V →L[K] V}
    (hc : Continuous h) (he : ∀ t, h t e = 0)
    (ha : ∀ t i x, h t (A i x) = A i (h t x))
    (hp : ∀ t x, p (h t x) = p (h t (p x)))
    (dm : ∀ t, HasDerivAt m (m' t) t) (dq : ∀ t, HasDerivAt q (q' t) t)
    (hm : ∀ t x y, m' t x y = m t (h t x) y + m t x (h t y) - h t (m t x y))
    (hq : ∀ t x, q' t x = q t (h t x) - h t (q t x)) (a b : ℝ) :
    Orbit e A p (m a) (q a) (m b) (q b) := by
  refine global_of_local (fun i j => Orbit e A p (m i) (q i) (m j) (q j))
    (fun _ => Orbit.refl) (fun _ _ => Orbit.symm) (fun _ _ _ => Orbit.trans) ?_ a b
  intro t
  obtain ⟨l, r, ht, g, hg, hi, dg⟩ := frame hc.neg t
  filter_upwards [hi, Ioo_mem_nhds ht.1 ht.2] with s hgs hs
  obtain ⟨G, hG⟩ := hgs
  have E : ∀ x, G x = g s x := fun x => DFunLike.congr_fun hG x
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · rw [E]
    refine unique hc.neg ht (dg e) (y := fun _ => e) ?_ (by simp [hg]) hs
    intro u _
    simpa [he] using hasDerivAt_const u e
  · intro i x
    rw [E, E]
    refine unique hc.neg ht (dg (A i x)) (y := fun u => A i (g u x)) ?_ (by simp [hg]) hs
    intro u hu
    simpa [ha] using constEvalD (A i) (dg x u hu)
  · intro x
    rw [E]
    let k := fun u => p.comp (-h u)
    have ck : Continuous k := continuous_const.clm_comp hc.neg
    have d1 : ∀ u ∈ Ioo l r, HasDerivAt (fun z => p (g z x)) (k u (p (g u x))) u := by
      intro u hu
      have hh := constEvalD p (dg x u hu)
      simp only [Pi.neg_apply, neg_apply, map_neg] at hh
      simpa only [k, ContinuousLinearMap.comp_apply, neg_apply, map_neg,
        ← hp u (g u x)] using hh
    have d0 : ∀ u ∈ Ioo l r, HasDerivAt (fun _ => (0 : V)) (k u 0) u :=
      fun u _ => by simpa using hasDerivAt_const u (0 : V)
    constructor
    · intro H
      simpa [hg] using unique ck hs d1 d0 H ht
    · intro H
      exact unique ck ht d1 d0 (by simpa [hg] using H) hs
  · intro x y
    rw [E, E, E]
    refine unique hc.neg ht (dg (m t x y)) (y := fun u => m u (g u x) (g u y)) ?_
      (by simp [hg]) hs
    intro u hu
    have H := evalD (evalD (dm u) (dg x u hu)) (dg y u hu)
    simp only [Pi.neg_apply, neg_apply, add_apply,
      hm, map_neg] at H
    convert H using 1
    simp only [Pi.neg_apply, neg_apply]
    abel
  · intro x
    rw [E, E]
    refine unique hc.neg ht (dg (q t x)) (y := fun u => q u (g u x)) ?_ (by simp [hg]) hs
    intro u hu
    have H := evalD (dq u) (dg x u hu)
    simp only [Pi.neg_apply, neg_apply, hq, map_neg] at H
    convert H using 1
    simp only [Pi.neg_apply, neg_apply]
    abel

end ProductRigidity
