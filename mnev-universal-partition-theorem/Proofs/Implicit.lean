module

public import Proofs.Interval

@[expose] public noncomputable section

open Filter Topology
namespace Mnev.Interval

variable {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The fibre coordinate has nonzero vertical derivative. -/
lemma nonsingular [FiniteDimensional ℝ X] (g : X → ℝ → ℝ) (x : X) (t : ℝ)
    (an : AnalyticAt ℝ (fun y : X × ℝ => (y.1,g y.1 y.2)) (x,t))
    (nz : ∃ d : ℝ, 0 < d ∧ HasDerivAt (g x) d t) :
    ∃ e : (X × ℝ) ≃L[ℝ] (X × ℝ),
      fderiv ℝ (fun y : X × ℝ => (y.1,g y.1 y.2)) (x,t) = e := by
  let F (y : X × ℝ) := (y.1,g y.1 y.2)
  let A := fderiv ℝ F (x,t)
  have D : HasFDerivAt F A (x,t) := an.hasStrictFDerivAt.hasFDerivAt
  have E := D.fst.unique hasFDerivAt_fst
  obtain ⟨d,pos,hd⟩ := nz
  have h : HasFDerivAt (fun z : X × ℝ => g z.1 z.2)
      (ContinuousLinearMap.snd ℝ X ℝ ∘L A) ((fun y => (x,y)) t) := D.snd
  have v : (A (0,1)).2 = d :=
    (h.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).unique hd
  have inj : Function.Injective A.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,r⟩ z
    change A (u,r) = 0 at z
    have e : (A (u,r)).1 = u := DFunLike.congr_fun E (u,r)
    rw [z] at e
    change 0 = u at e
    subst u
    rw [show ((0,r) : X × ℝ) = r • ((0,1) : X × ℝ) by simp,map_smul] at z
    have rr : r * d = 0 := by
      rw [← v]; exact congrArg Prod.snd z
    rw [(mul_eq_zero.mp rr).resolve_right pos.ne']
    rfl
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv,rfl⟩

lemma local_solution [FiniteDimensional ℝ X] [CompleteSpace X] (g : X → ℝ → ℝ)
    (x : X) (t : ℝ) (v : X → ℝ)
    (an : AnalyticAt ℝ (fun y : X × ℝ => (y.1,g y.1 y.2)) (x,t))
    (nz : ∃ d : ℝ, 0 < d ∧ HasDerivAt (g x) d t)
    (av : AnalyticAt ℝ v x) (eq : g x t = v x) :
    ∃ z, AnalyticAt ℝ z x ∧ z x = t ∧ ∀ᶠ u in 𝓝 x, g u (z u) = v u := by
  let F (y : X × ℝ) := (y.1,g y.1 y.2)
  obtain ⟨e,he⟩ := nonsingular g x t an nz
  have hs : HasStrictFDerivAt F (e : _ →L[ℝ] _) (x,t) := he ▸ an.hasStrictFDerivAt
  let R := hs.toOpenPartialHomeomorph F
  have sr : (x,t) ∈ R.source := hs.mem_toOpenPartialHomeomorph_source
  have iv : AnalyticAt ℝ R.symm (R (x,t)) := R.analyticAt_symm' sr an he
  let H (u : X) := (u,v u)
  have ah : AnalyticAt ℝ H x := analyticAt_id.prod av
  have eh : H x = R (x,t) := Prod.ext rfl eq.symm
  rw [← eh] at iv
  let z (u : X) := (R.symm (H u)).2
  have az : AnalyticAt ℝ z x := analyticAt_snd.comp (iv.comp ah)
  refine ⟨z,az,by unfold z; rw [eh,R.left_inv sr],?_⟩
  have hx : H x ∈ R.target := eh.symm ▸ R.map_source sr
  filter_upwards [ah.continuousAt.eventually (R.eventually_right_inverse hx)] with u h
  have f : (R.symm (H u)).1 = u := congrArg Prod.fst h
  have g' : g (R.symm (H u)).1 (z u) = v u := congrArg Prod.snd h
  rw [f] at g'
  exact g'

lemma analytic [FiniteDimensional ℝ X] [CompleteSpace X]
    (a b : X → I → ℝ) (z : X → ℝ) (x : X)
    (ha : ∀ i, AnalyticAt ℝ (fun u => a u i) x) (hb : ∀ i, AnalyticAt ℝ (fun u => b u i) x)
    (admissible : ∀ u, region (a u) (b u) (z u))
    (an : AnalyticAt ℝ (fun u => flatten (a u) (b u) (z u)) x) :
    AnalyticAt ℝ z x := by
  let g (u : X) := flatten (a u) (b u)
  let v (u : X) := g u (z u)
  have both : AnalyticAt ℝ (fun y : X × ℝ => (y.1,g y.1 y.2)) (x,z x) := by
    apply analyticAt_fst.prod
    unfold g flatten
    apply analyticAt_snd.sub
    apply Finset.analyticAt_fun_sum (f := fun i (y : X × ℝ) => slope (a y.1) (b y.1) y.2 i)
    intro i _
    have ax : AnalyticAt ℝ (fun y : X × ℝ => a y.1 i) (x,z x) :=
      AnalyticAt.comp (g := fun u => a u i) (ha i) analyticAt_fst
    have bx : AnalyticAt ℝ (fun y : X × ℝ => b y.1 i) (x,z x) :=
      AnalyticAt.comp (g := fun u => b u i) (hb i) analyticAt_fst
    exact bx.div (ax.add (bx.mul analyticAt_snd)) (admissible x i).ne'
  obtain ⟨t,at',et,ht⟩ := local_solution g x (z x) v both (derivative (admissible x)) an rfl
  have localRegion : ∀ᶠ u in 𝓝 x, region (a u) (b u) (t u) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun u => a u i + b u i * t u) x :=
      ((ha i).add ((hb i).mul at')).continuousAt
    apply hc.eventually (lt_mem_nhds _)
    change 0 < a x i + b x i * t x
    rw [et]
    exact admissible x i
  apply at'.congr
  filter_upwards [localRegion,ht] with u hu e
  exact unique hu (admissible u) e

end Mnev.Interval
