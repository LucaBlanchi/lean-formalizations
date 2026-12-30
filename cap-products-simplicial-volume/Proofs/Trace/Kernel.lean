module

public import Proofs.Trace.Matrix

/-! Generation of both algebraic kernels by a common projection. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


def test (T : H →ₗᵢ[ℂ] K) (x : Fin n → Alg B) : V n H →L[ℂ] K :=
  ∑ i, (x i).val.comp (T.toContinuousLinearMap.comp (PiLp.proj 2 _ i))

omit [CompleteSpace H] in
theorem test_apply (T : H →ₗᵢ[ℂ] K) (x : Fin n → Alg B) (u : V n H) :
    test T x u = ∑ i, (x i).val (T (u i)) := by
  rw [test,_root_.sum_apply]
  rfl

variable (a : Mat (Alg A) n m)

theorem read_back (f : Alg A →+* Alg B)
    (T : H →ₗᵢ[ℂ] K) (ht : ∀ (b : Alg A) (z : H), T (b.val z) = (f b).val (T z))
    (x : Fin n → Alg B) (hx : x ∈ (row (lift f a)).ker) (j : Fin n) (z : H) :
    (row (lift f (p a)) x j).val (T z) = (x j).val (T z) := by
  have hw : cols a ≤ (test T x).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (test T x).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨l,u,rfl⟩
    change test T x (col a l u) = 0
    rw [test_apply]
    have e := congrFun (LinearMap.mem_ker.mp hx) l
    change ∑ i, x i * f (a i l) = 0 at e
    have q := congrArg (fun b : Alg B => b.val (T u)) e
    rw [val_sum] at q
    change ∑ i, (x i).val (T ((a i l).val u)) = 0
    simp only [ht]
    exact q
  have he : test T x (proj a (inj j z)) = test T x (inj j z) := by
    rw [proj_apply,map_sub,show test T x ((cols a).starProjection (inj j z)) = 0 from
      hw ((cols a).starProjection_apply_mem _),sub_zero]
  have hs : test T x (inj j z) = (x j).val (T z) := by
    rw [test_apply]
    simp [inj_apply,apply_ite]
  rw [← hs,← he,test_apply]
  change (∑ i, x i * f (p a i j)).val (T z) = ∑ i, (x i).val (T ((p a i j).val z))
  simp only [val_sum,ht]
  rfl

theorem ker_source : (row a).ker = (row (p a)).range := by
  refine le_antisymm ?_ (row_zero _ _ (p_zero a))
  intro x hx
  refine ⟨x,?_⟩
  funext j
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact read_back a (RingHom.id _) (LinearIsometry.id) (fun _ _ => rfl) x hx j

theorem ker_target {f : Alg A →⋆ₐ[ℂ] Alg B} (h : Preserves f ξ η) :
    (row (lift f.toRingHom a)).ker = (row (lift f.toRingHom (p a))).range := by
  refine le_antisymm ?_ (row_zero _ _ (lift_zero _ (p_zero a)))
  intro x hx
  obtain ⟨T,ht,hi⟩ := intertwiner h
  refine ⟨x,?_⟩
  funext j
  apply sub_eq_zero.mp
  apply h.2.1
  change (row (lift f.toRingHom (p a)) x j).val η - (x j).val η = 0
  rw [← ht,read_back a _ T hi x hx j,sub_self]

end CapVolume.Trace
