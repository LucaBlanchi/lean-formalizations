module

public import Matrices.PrescribedFiniteSaturate
public import Matrices.PrescribedFiniteLattice

@[expose] public section

namespace Matrices.Prescribed.FinCoords
open NumberField Matrix Module LocalOrder
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n a k : ℕ} (e : FinCoords K n a)
    (g : FiniteAdelicGL ℚ n)

theorem normalized_integral (h : e.normalized g) :
    ∀ x ∈ e.lattice g,integralVec x := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (e.mem_lattice g).mp hx
  rw [← generators_apply]
  exact integralVec_mul _ h.1 (fun i => e.scalar _ (hy _))

theorem normalized_span (h : e.normalized g) :
    ∀ x, diagVec x ∈ Submodule.span (finInt K) (e.lattice g : Set (Fin a → FinRing K)) := by
  obtain ⟨N,hN,he⟩ := h.2
  intro x
  let y := N *ᵥ diagVec x
  have hy : integralVec y := integralVec_mul N hN (integralVec_diag _)
  have he' : e.generators g *ᵥ y = diagVec x := by
    unfold y;rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]
  rw [← he',col_sum]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem _ (⟨y j,hy j⟩ : finInt K)
  apply Submodule.subset_span
  exact (e.mem_lattice g).mpr ⟨Pi.single j 1,integralVec_basis j,by rw [Matrix.mulVec_single_one];rfl⟩

theorem normalized_action (h : e.normalized g) (v : FiniteAdelicGL K a)
    (hv : v ∈ IntegralFiniteGL K a) : e.normalized (g * e.action v) := by
  obtain ⟨hm,N,hN,hM⟩ := h
  have ht := (finiteIntegral_entries v.val).mp hv.1
  have hs := (finiteIntegral_entries v.inv).mp hv.2
  rw [normalized,generators_action]
  refine ⟨?_,N*v.val,?_,?_⟩
  · intro i j
    rw [Matrix.mul_apply]
    exact (finInt K).sum_mem fun l _ => (finInt K).mul_mem (hs _ _) (hm _ _)
  · intro i j
    rw [Matrix.mul_apply]
    exact (finInt K).sum_mem fun l _ => (finInt K).mul_mem (hN _ _) (ht _ _)
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (e.generators g),hM,Matrix.one_mul,v.inv_val]

def stable (P : PowerOrder (𝓞 K) k) :=
  ∀ x ∈ e.lattice g,diagInt K P.θ • x ∈ e.lattice g

theorem stable_action {P : PowerOrder (𝓞 K) k} (h : e.stable g P) (v : FiniteAdelicGL K a) :
    e.stable (g * e.action v) P := by
  intro x hx
  rw [lattice_action,Matrix.mulVec_smul]
  exact h _ ((e.lattice_action _ _ _).mp hx)

def regular (P : PowerOrder (𝓞 K) k) :=
  (∀ x ∈ e.lattice g,integralVec x) ∧ P.IsGlobal (finitePull (e.lattice g))

theorem regular_of_normalized {P : PowerOrder (𝓞 K) k} (h : e.normalized g)
    (hs : e.stable g P) : e.regular g P :=
  ⟨e.normalized_integral g h,finite_pull_global P (e.normalized_integral g h)
    (e.thick g) hs (e.normalized_span g h)⟩

theorem regular_cover {P : PowerOrder (𝓞 K) k} (hs : e.stable g P) :
    ∃ t : FiniteAdelicGL K a,∀ u ∈ IntegralFiniteGL K a,
      e.regular (g * e.action (t * u⁻¹)) P := by
  obtain ⟨t,ht⟩ := e.exists_normalized g
  refine ⟨t,fun u hu => e.regular_of_normalized _ ?_ (e.stable_action _ hs _)⟩
  rw [map_mul,← mul_assoc]
  exact e.normalized_action _ ht _ ((IntegralFiniteGL K a).inv_mem hu)

end
end Matrices.Prescribed.FinCoords
