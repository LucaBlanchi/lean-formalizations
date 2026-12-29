module

public import Proofs.Rational

@[expose] public noncomputable section

namespace ProfiniteFibres

open Subgroup
open scoped Pointwise

variable {ι W R J : Type} [Group R] [Group W] [Group J]

/-- Every finite-index subgroup acts irreducibly over the rationals. -/
def Hereditary (ρ : R →* GL ι) :=
  ∀ (K : Subgroup R) [K.FiniteIndex] (U : Submodule ℚ (Space ι)),
    (∀ g ∈ K, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤

lemma promotes [Finite ι] {ρ : R →* GL ι} (h : Hereditary ρ)
    (p q : W →* R) [p.range.FiniteIndex] (T : Space ι →ₗ[ℚ] Space ι) (ht : T ≠ 0)
    (hT : ∀ w a, T (ρ (p w) a) = ρ (q w) (T a)) :
    ∃ S : GL ι, ∀ w, ρ (q w) = MulAut.conj S (ρ (p w)) := by
  have inv : ∀ g ∈ p.range, ∀ x ∈ LinearMap.ker T, ρ g x ∈ LinearMap.ker T := by
    rintro _ ⟨w,rfl⟩ x hx
    rw [LinearMap.mem_ker,hT,LinearMap.mem_ker.mp hx,map_zero]
  have hi := LinearMap.ker_eq_bot.mp ((h p.range _ inv).resolve_right (fun e =>
    ht (LinearMap.ker_eq_top.mp e)))
  let S := LinearEquiv.ofBijective T ⟨hi,LinearMap.surjective_of_injective hi⟩
  refine ⟨S,?_⟩
  intro w
  rw [MulAut.conj_apply,eq_mul_inv_iff_mul_eq]
  apply LinearEquiv.ext
  exact fun a => (hT w a).symm

lemma conjugacy_criterion (r : R →* J) (hr : Function.Injective r)
    (hc : Commensurable.commensurator r.range = r.range)
    (p q : W →* R) [p.range.FiniteIndex] [q.range.FiniteIndex]
    (T : J) (h : ∀ w, r (q w) = MulAut.conj T (r (p w))) :
    ∃ c : R, ∀ w, q w = MulAut.conj c (p w) := by
  have eq : r.comp q = (MulAut.conj T).toMonoidHom.comp (r.comp p) :=
    MonoidHom.ext h
  have hc' (f : W →* R) [f.range.FiniteIndex] :
      (r.comp f).range.Commensurable r.range := by
    rw [MonoidHom.range_comp]
    simpa only [Subgroup.map_top] using (Commensurable.top_right_iff.mpr (inferInstance : f.range.FiniteIndex)).map r
  have e : T ∈ r.range := by
    rw [← hc,Commensurable.commensurator_mem_iff]
    apply ((hc' p).symm.map (MulAut.conj T).toMonoidHom).trans
    have hh := hc' q
    rw [eq,MonoidHom.range_comp] at hh
    exact hh
  obtain ⟨c,rfl⟩ := e
  exact ⟨c,fun w => hr (by rw [h]; simp [MulAut.conj_apply])⟩

theorem projective_rigid [Finite ι] (σ : R →* MulAut (Lattice ι))
    (ρ : R →* GL ι) (hρ : ∀ w a, ρ w (inc a) = inc (σ w a))
    (hi : Hereditary ρ) (P : GL ι →* J)
    (hp : Function.Injective (P.comp ρ))
    (hc : Commensurable.commensurator (P.comp ρ).range = (P.comp ρ).range) :
    Rigid σ := by
  intro W _ p q _ _ T ht hT
  obtain ⟨S,hS⟩ := promotes hi p q (extendQ T) (extendQ_ne ht)
    (fun w => lift_intertwiner σ ρ hρ T _ _ (hT w))
  apply conjugacy_criterion _ hp hc p q (P S)
  intro w
  simp [hS,MulAut.conj_apply]

end ProfiniteFibres
